/- GID: D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/LaurentSystemResidueChart
   mirror-E: none(waiver:rational-recurrence-proof)
   anchors: []
   utility: none
   digest: Five-step residue transition for Svinin's rational ratio map. -/

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform rational residue chart for the ratio recurrence of Svinin's coupled system. -/

set_option autoImplicit false

namespace LaurentSystemGcdPowerOfTwo.ResidueChart

def step (v w : ℚ) : ℚ := (4 * w + 2) / (v * w * (w + 4))

private theorem step_pos {v w : ℚ} (hv : 0 < v) (hw : 0 < w) : 0 < step v w := by
  dsimp [step]
  positivity

private def primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

attribute [local instance] primeTwo

local notation "val₂" => padicValRat 2

private def modTwo : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) _

/-- A residue of a rational with odd denominator, defined by an integer presentation. -/
def Res (q : ℚ) (r : ZMod 8) : Prop :=
  ∃ a b : ℤ, q = (a : ℚ) / (b : ℚ) ∧ (b : ZMod 2) ≠ 0 ∧
    (a : ZMod 8) = r * (b : ZMod 8)

private theorem Res.nat (n : ℕ) : Res n n :=
  ⟨n, 1, by simp, by simp, by simp⟩

private theorem Res.add {q t : ℚ} {r s : ZMod 8} (hq : Res q r) (ht : Res t s) :
    Res (q + t) (r + s) := by
  obtain ⟨a, b, rfl, hb, ha⟩ := hq
  obtain ⟨c, d, rfl, hd, hc⟩ := ht
  have hb' : b ≠ 0 := fun h => hb (by simp [h])
  have hd' : d ≠ 0 := fun h => hd (by simp [h])
  refine ⟨a * d + c * b, b * d, ?_, by simpa using mul_ne_zero hb hd, ?_⟩
  · push_cast
    field_simp
  · simp only [Int.cast_add, Int.cast_mul, ha, hc]
    ring

private theorem Res.mul {q t : ℚ} {r s : ZMod 8} (hq : Res q r) (ht : Res t s) :
    Res (q * t) (r * s) := by
  obtain ⟨a, b, rfl, hb, ha⟩ := hq
  obtain ⟨c, d, rfl, hd, hc⟩ := ht
  refine ⟨a * c, b * d, ?_, by simpa using mul_ne_zero hb hd, ?_⟩
  · push_cast
    exact div_mul_div_comm _ _ _ _
  · simp only [Int.cast_mul, ha, hc]
    ring

private theorem Res.div {q t : ℚ} {r s : ZMod 8} (hq : Res q (r * s)) (ht : Res t s)
    (hs : modTwo s ≠ 0) : Res (q / t) r := by
  obtain ⟨a, b, rfl, hb, ha⟩ := hq
  obtain ⟨c, d, rfl, hd, hc⟩ := ht
  have hc' : (c : ZMod 2) ≠ 0 := by
    have he := congrArg modTwo hc
    simp only [map_mul, modTwo, map_intCast] at he
    rw [he]
    exact mul_ne_zero hs hd
  refine ⟨a * d, b * c, ?_, by simpa using mul_ne_zero hb hc', ?_⟩
  · push_cast
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  · simp only [Int.cast_mul, ha, hc]
    ring

private theorem val₂_of_odd {a : ℤ} (ha : (a : ZMod 2) ≠ 0) : val₂ (a : ℚ) = 0 := by
  have hd := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).2 h)
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hd]
  rfl

private theorem Res.val_unit {q : ℚ} {r : ZMod 8} (h : Res q r) (hr : modTwo r ≠ 0) :
    val₂ q = 0 := by
  obtain ⟨a, b, rfl, hb, ha⟩ := h
  have ha' : (a : ZMod 2) ≠ 0 := by
    have he := congrArg modTwo ha
    simp only [map_mul, modTwo, map_intCast] at he
    rw [he]
    exact mul_ne_zero hr hb
  have han : a ≠ 0 := fun h => ha' (by simp [h])
  have hbn : b ≠ 0 := fun h => hb (by simp [h])
  rw [padicValRat.div (Int.cast_ne_zero.mpr han) (Int.cast_ne_zero.mpr hbn),
    val₂_of_odd ha', val₂_of_odd hb, sub_zero]

private theorem val₂_two : val₂ 2 = 1 :=
  show val₂ (↑(2 : ℕ)) = 1 from padicValRat.self (by decide : 1 < 2)

private theorem Res.val_even {q : ℚ} {r k : ℕ} (h : Res q r) (m t : ℤ)
    (hr : (r : ℤ) = 2 ^ k * m) (hm : (m : ZMod 2) ≠ 0) (ht : (8 : ℤ) = 2 ^ k * (2 * t)) :
    val₂ q = k := by
  obtain ⟨a, b, rfl, hb, ha⟩ := h
  have hc : (8 : ℤ) ∣ a - (r : ℤ) * b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1
    simpa [Int.cast_sub, Int.cast_mul, ha]
  obtain ⟨c, hc⟩ := hc
  let oddPart := m * b + 2 * t * c
  have ho : (oddPart : ZMod 2) ≠ 0 := by
    simpa [oddPart, show (2 : ZMod 2) = 0 by decide] using mul_ne_zero hm hb
  have hae : a = 2 ^ k * oddPart := by
    rw [hr, ht] at hc
    dsimp [oddPart]
    linear_combination hc
  have hbn : b ≠ 0 := fun h => hb (by simp [h])
  have hon : oddPart ≠ 0 := fun h => ho (by simp [h])
  rw [hae]
  push_cast
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hodd : (oddPart : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hon
  rw [padicValRat.div (mul_ne_zero hpow hodd) (Int.cast_ne_zero.mpr hbn),
    padicValRat.mul hpow hodd, val₂_of_odd ho, val₂_of_odd hb,
    padicValRat.pow, val₂_two]
  simp

private theorem val₂_four : val₂ 4 = 2 := Res.val_even (Res.nat 4) 1 1
  (by norm_num : (4 : ℤ) = 2 ^ 2 * 1) (by decide) (by norm_num)

private theorem val₂_eight : val₂ 8 = 3 := by
  rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat.pow, val₂_two]
  norm_num

def ratioBlock (u w : ℚ) : ℕ → ℚ
  | 0 => u
  | 1 => w / 2
  | n + 2 => step (ratioBlock u w n) (ratioBlock u w (n + 1))

private structure Chart (K : Type) where
  z : K
  R : K
  A : K
  B : K
  C : K
  D : K
  E : K
  F : K

private def chart {K : Type} [CommSemiring K] (u w : K) : Chart K :=
  let z := w + 1
  let R := u * w * (w + 8)
  let A := R + 16 * z
  let B := R + 2 * z
  let C := u * (w + 8) * A + 4 * z * B
  let D := u * (w + 8) * A + 32 * z * B
  let E := u * A * (8 * w * B + A) + 32 * z ^ 2 * B * (u * w + 2)
  let F := u * (w + 8) ^ 2 * A * (u * w + 2) + 4 * w * B ^ 2 + 32 * A * B
  ⟨z, R, A, B, C, D, E, F⟩

private theorem chart_formula {u w : ℚ} (hu : 0 < u) (hw : 0 < w) :
    let c := chart u w
    let v := ratioBlock u w
    v 2 = 8 * c.z / c.R ∧
    v 3 = u * (w + 8) * c.A / (8 * c.z * c.B) ∧
    v 4 = 4 * w * c.B * c.C / (c.A * c.D) ∧
    v 5 = c.D * c.E / (u * w * c.C * c.F) ∧
    2 * v 6 = u * c.A * c.F * (2 * c.D * c.E + u * w * c.C * c.F) /
      (c.B * c.E * (c.D * c.E + 4 * (u * w * c.C * c.F))) := by
  let c := chart u w
  let v := ratioBlock u w
  change v 2 = _ ∧ v 3 = _ ∧ v 4 = _ ∧ v 5 = _ ∧ 2 * v 6 = _
  have hz : 0 < c.z := by dsimp [c, chart]; positivity
  have hR : 0 < c.R := by dsimp [c, chart]; positivity
  have hA : 0 < c.A := by dsimp [c, chart]; positivity
  have hB : 0 < c.B := by dsimp [c, chart]; positivity
  have hC : 0 < c.C := by dsimp [c, chart]; positivity
  have hD : 0 < c.D := by dsimp [c, chart]; positivity
  have hE : 0 < c.E := by dsimp [c, chart]; positivity
  have hF : 0 < c.F := by dsimp [c, chart]; positivity
  have h1 : w * c.B + c.A = c.z * (w + 8) * (u * w + 2) := by dsimp [c, chart]; ring
  have h2 : w * c.B * c.C + c.A * c.D = c.z * c.F := by
    change w * c.B * (u * (w + 8) * c.A + 4 * c.z * c.B) +
      c.A * (u * (w + 8) * c.A + 32 * c.z * c.B) =
      c.z * (u * (w + 8) ^ 2 * c.A * (u * w + 2) + 4 * w * c.B ^ 2 + 32 * c.A * c.B)
    linear_combination u * (w + 8) * c.A * h1
  have h3 : 8 * w * c.B * c.C + c.A * c.D = (w + 8) * c.E := by
    change 8 * w * c.B * (u * (w + 8) * c.A + 4 * c.z * c.B) +
      c.A * (u * (w + 8) * c.A + 32 * c.z * c.B) =
      (w + 8) * (u * c.A * (8 * w * c.B + c.A) + 32 * c.z ^ 2 * c.B * (u * w + 2))
    linear_combination 32 * c.z * c.B * h1
  have hv2 : v 2 = 8 * c.z / c.R := by
    change step u (w / 2) = 8 * (w + 1) / (u * w * (w + 8))
    unfold step
    field_simp (disch := positivity)
    <;> ring
  have hv3 : v 3 = u * (w + 8) * c.A / (8 * c.z * c.B) := by
    change step (w / 2) (v 2) = _
    rw [hv2]
    have ha : 4 * (8 * c.z / c.R) + 2 = 2 * c.A / c.R := by
      change _ = 2 * (c.R + 16 * c.z) / c.R
      field_simp
      <;> ring
    have hb : 8 * c.z / c.R + 4 = 4 * c.B / c.R := by
      change _ = 4 * (c.R + 2 * c.z) / c.R
      field_simp
      <;> ring
    unfold step
    rw [ha, hb]
    field_simp (disch := positivity)
    change _ = _
    have hr : c.R = u * w * (w + 8) := rfl
    rw [hr]
    ring
  have hv4 : v 4 = 4 * w * c.B * c.C / (c.A * c.D) := by
    change step (v 2) (v 3) = _
    rw [hv2, hv3]
    let N := u * (w + 8) * c.A
    have hN : 0 < N := by dsimp [N]; positivity
    have hc : 4 * (N / (8 * c.z * c.B)) + 2 = 4 * c.C / (8 * c.z * c.B) := by
      change _ = 4 * (N + 4 * c.z * c.B) / (8 * c.z * c.B)
      field_simp (disch := positivity)
      <;> ring
    have hd : N / (8 * c.z * c.B) + 4 = c.D / (8 * c.z * c.B) := by
      change _ = (N + 32 * c.z * c.B) / (8 * c.z * c.B)
      field_simp (disch := positivity)
      <;> ring
    change step (8 * c.z / c.R) (N / (8 * c.z * c.B)) = _
    unfold step
    rw [hc, hd]
    field_simp (disch := positivity)
    rw [show c.R = u * w * (w + 8) from rfl]
    dsimp [N]
    ring
  have hv5 : v 5 = c.D * c.E / (u * w * c.C * c.F) := by
    change step (v 3) (v 4) = _
    rw [hv3, hv4]
    have hh : 4 * w * c.B * c.C / (c.A * c.D) + 4 = 4 * (c.z * c.F) / (c.A * c.D) := by
      rw [← h2]
      field_simp (disch := positivity)
      <;> ring
    have he : 4 * (4 * w * c.B * c.C / (c.A * c.D)) + 2 =
        2 * ((w + 8) * c.E) / (c.A * c.D) := by
      rw [← h3]
      field_simp (disch := positivity)
      <;> ring
    unfold step
    rw [hh, he]
    field_simp (disch := positivity)
    <;> ring
  have hv6 : 2 * v 6 = u * c.A * c.F * (2 * c.D * c.E + u * w * c.C * c.F) /
      (c.B * c.E * (c.D * c.E + 4 * (u * w * c.C * c.F))) := by
    change 2 * step (v 4) (v 5) = _
    rw [hv4, hv5]
    unfold step
    field_simp (disch := positivity)
    <;> ring
  exact ⟨hv2, hv3, hv4, hv5, hv6⟩

private structure ChartRes (c : Chart ℚ) (r : Chart (ZMod 8)) : Prop where
  z : Res c.z r.z
  R : Res c.R r.R
  A : Res c.A r.A
  B : Res c.B r.B
  C : Res c.C r.C
  D : Res c.D r.D
  E : Res c.E r.E
  F : Res c.F r.F

private theorem chart_res {u w : ℚ} {u₀ w₀ : ZMod 8} (hu : Res u u₀) (hw : Res w w₀) :
    ChartRes (chart u w) (chart u₀ w₀) := by
  have hz := hw.add (Res.nat 1)
  have hw8 := hw.add (Res.nat 8)
  have huw := (hu.mul hw).add (Res.nat 2)
  have hR := (hu.mul hw).mul hw8
  have hA := hR.add ((Res.nat 16).mul hz)
  have hB := hR.add ((Res.nat 2).mul hz)
  have hN := (hu.mul hw8).mul hA
  have hC := hN.add (((Res.nat 4).mul hz).mul hB)
  have hD := hN.add (((Res.nat 32).mul hz).mul hB)
  have hE := ((hu.mul hA).mul ((((Res.nat 8).mul hw).mul hB).add hA)).add
    ((((Res.nat 32).mul (hz.mul hz)).mul hB).mul huw)
  have hF := (((hu.mul (hw8.mul hw8)).mul hA).mul huw).add
    (((Res.nat 4).mul hw).mul (hB.mul hB)) |>.add (((Res.nat 32).mul hA).mul hB)
  simpa only [pow_two] using (show ChartRes (chart u w) (chart u₀ w₀) from
    ⟨hz, hR, hA, hB, hC, hD, by simpa only [chart, pow_two, Nat.cast_ofNat, Nat.cast_one] using hE,
      by simpa only [chart, pow_two, Nat.cast_ofNat, Nat.cast_one] using hF⟩)

private theorem block_pos {u w : ℚ} (hu : 0 < u) (hw : 0 < w) (n : ℕ) :
    0 < ratioBlock u w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact hu
    | 1 => exact div_pos hw (by norm_num)
    | n + 2 =>
      rw [ratioBlock]
      exact step_pos (ih n (by omega)) (ih (n + 1) (by omega))

def inputU (e : Bool) : ZMod 8 := if e then 1 else 3
def inputW (e : Bool) : ZMod 8 := if e then 3 else 1
def ratioVals (e : Bool) : Fin 5 → ℤ :=
  ![0, -1, if e then 5 else 4, if e then -5 else -4, 2]
def shiftVals (e : Bool) : Fin 6 → ℤ :=
  ![0, -1, 2, if e then -5 else -4, if e then 4 else 3, 0]

/-- The two residue classes alternate after five steps, with the stated valuations
for the ratios and their shifts by four. -/
theorem chart_transition (e : Bool) {u w : ℚ} (hu : 0 < u) (hw : 0 < w)
    (hu₀ : Res u (inputU e)) (hw₀ : Res w (inputW e)) :
    let v := ratioBlock u w
    Res (v 5) (inputU (!e)) ∧ Res (2 * v 6) (inputW (!e)) ∧
    (∀ i : Fin 5, val₂ (v i) = ratioVals e i) ∧
    (∀ i : Fin 6, val₂ (4 + v i) = shiftVals e i) := by
  let c := chart u w
  let r := chart (inputU e) (inputW e)
  let v := ratioBlock u w
  obtain ⟨hv2, hv3, hv4, hv5, hv6⟩ := chart_formula hu hw
  change v 2 = 8 * c.z / c.R at hv2
  change v 3 = u * (w + 8) * c.A / (8 * c.z * c.B) at hv3
  change v 4 = 4 * w * c.B * c.C / (c.A * c.D) at hv4
  change v 5 = c.D * c.E / (u * w * c.C * c.F) at hv5
  change 2 * v 6 = u * c.A * c.F * (2 * c.D * c.E + u * w * c.C * c.F) /
    (c.B * c.E * (c.D * c.E + 4 * (u * w * c.C * c.F))) at hv6
  have h := chart_res hu₀ hw₀
  have hwp : Res (w + 8) (inputW e + 8) := hw₀.add (Res.nat 8)
  have hvalz : val₂ c.z = if e then 2 else 1 := by
    cases e
    · exact Res.val_even h.z 1 2 (by norm_num : (2 : ℤ) = 2 ^ 1 * 1)
        (by decide) (by norm_num)
    · exact Res.val_even h.z 1 1 (by norm_num : (4 : ℤ) = 2 ^ 2 * 1)
        (by decide) (by norm_num)
  have hscaled : Res (w * c.B * c.C / (c.A * c.D)) (if e then 3 else 5) := by
    refine Res.div ?_ (h.A.mul h.D) (by cases e <;> decide)
    have he := (hw₀.mul h.B).mul h.C
    change Res _ (inputW e * r.B * r.C) at he
    rwa [show inputW e * r.B * r.C = (if e then 3 else 5) * (r.A * r.D) by
      cases e <;> decide] at he
  have hres5 : Res (v 5) (inputU (!e)) := by
    rw [hv5]
    refine Res.div ?_ (((hu₀.mul hw₀).mul h.C).mul h.F) (by cases e <;> decide)
    have he := h.D.mul h.E
    change Res _ (r.D * r.E) at he
    rwa [show r.D * r.E = inputU (!e) * (inputU e * inputW e * r.C * r.F) by
      cases e <;> decide] at he
  have hres6 : Res (2 * v 6) (inputW (!e)) := by
    rw [hv6]
    have hDE := h.D.mul h.E
    have hUWCF := ((hu₀.mul hw₀).mul h.C).mul h.F
    refine Res.div ?_ ((h.B.mul h.E).mul (hDE.add ((Res.nat 4).mul hUWCF)))
      (by cases e <;> decide)
    have he := ((hu₀.mul h.A).mul h.F).mul (((Res.nat 2).mul h.D |>.mul h.E).add hUWCF)
    change Res _ (inputU e * r.A * r.F * (2 * r.D * r.E + inputU e * inputW e * r.C * r.F)) at he
    rwa [show inputU e * r.A * r.F * (2 * r.D * r.E + inputU e * inputW e * r.C * r.F) =
      inputW (!e) * (r.B * r.E * (r.D * r.E + 4 * (inputU e * inputW e * r.C * r.F))) by
      cases e <;> decide] at he
  have hv0val : val₂ (v 0) = 0 := hu₀.val_unit (by cases e <;> decide)
  have hv1val : val₂ (v 1) = -1 := by
    change val₂ (w / 2) = -1
    rw [padicValRat.div hw.ne' (by norm_num), hw₀.val_unit (by cases e <;> decide), val₂_two]
    norm_num
  have hcpos : 0 < c.z := by dsimp [c, chart]; positivity
  have hrpos : 0 < c.R := by dsimp [c, chart]; positivity
  have hbpos : 0 < c.B := by dsimp [c, chart]; positivity
  have hapos : 0 < c.A := by dsimp [c, chart]; positivity
  have h8z : 0 < 8 * c.z := by positivity
  have hv2val : val₂ (v 2) = if e then 5 else 4 := by
    rw [hv2, padicValRat.div h8z.ne' hrpos.ne',
      padicValRat.mul (by norm_num) hcpos.ne', val₂_eight, hvalz,
      h.R.val_unit (by cases e <;> decide)]
    cases e <;> decide
  have hv3val : val₂ (v 3) = if e then -5 else -4 := by
    have hwp' : 0 < w + 8 := by positivity
    rw [hv3, padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (mul_pos hu hwp').ne' hapos.ne', padicValRat.mul hu.ne' hwp'.ne',
      padicValRat.mul h8z.ne' hbpos.ne', padicValRat.mul (by norm_num) hcpos.ne',
      hu₀.val_unit (by cases e <;> decide), hwp.val_unit (by cases e <;> decide),
      h.A.val_unit (by cases e <;> decide), val₂_eight, hvalz,
      h.B.val_unit (by cases e <;> decide)]
    cases e <;> decide
  have hv4scale : v 4 = 4 * (w * c.B * c.C / (c.A * c.D)) := by rw [hv4]; ring
  have hunitpos : 0 < w * c.B * c.C / (c.A * c.D) := by dsimp [c, chart]; positivity
  have hv4val : val₂ (v 4) = 2 := by
    rw [hv4scale, padicValRat.mul (by norm_num) hunitpos.ne', val₂_four,
      hscaled.val_unit (by cases e <;> decide), add_zero]
  have hshift0 : val₂ (4 + v 0) = 0 :=
    ((Res.nat 4).add hu₀).val_unit (by cases e <;> decide)
  have hshift1 : val₂ (4 + v 1) = -1 := by
    have he : 4 + v 1 = (w + 8) / 2 := by change 4 + w / 2 = _; ring
    rw [he, padicValRat.div (by positivity) (by norm_num),
      hwp.val_unit (by cases e <;> decide), val₂_two]
    norm_num
  have hshift2 : val₂ (4 + v 2) = 2 := by
    have he : 4 + v 2 = 4 * c.B / c.R := by
      rw [hv2]
      change 4 + 8 * c.z / c.R = 4 * (c.R + 2 * c.z) / c.R
      field_simp (disch := positivity)
      <;> ring
    rw [he, padicValRat.div (by positivity) hrpos.ne',
      padicValRat.mul (by norm_num) hbpos.ne', val₂_four,
      h.B.val_unit (by cases e <;> decide), h.R.val_unit (by cases e <;> decide)]
    norm_num
  have hshift3 : val₂ (4 + v 3) = if e then -5 else -4 := by
    have hlt : val₂ (v 3) < val₂ 4 := by rw [hv3val, val₂_four]; cases e <;> decide
    have hp := block_pos hu hw 3
    have hp' : 0 < v 3 := hp
    rw [add_comm, padicValRat.add_eq_of_lt (by positivity) hp'.ne' (by norm_num) hlt, hv3val]
  have hshift4 : val₂ (4 + v 4) = if e then 4 else 3 := by
    rw [hv4scale, show 4 + 4 * (w * c.B * c.C / (c.A * c.D)) =
      4 * (w * c.B * c.C / (c.A * c.D) + 1) by ring,
      padicValRat.mul (by norm_num) (by positivity), val₂_four]
    have he := hscaled.add (Res.nat 1)
    cases e
    · have he' : Res (w * c.B * c.C / (c.A * c.D) + 1) (6 : ℕ) := he
      rw [Res.val_even he' 3 2 (by norm_num : (6 : ℤ) = 2 ^ 1 * 3) (by decide) (by norm_num)]
      decide
    · have he' : Res (w * c.B * c.C / (c.A * c.D) + 1) (4 : ℕ) := he
      rw [Res.val_even he' 1 1 (by norm_num : (4 : ℤ) = 2 ^ 2 * 1) (by decide) (by norm_num)]
      decide
  have hshift5 : val₂ (4 + v 5) = 0 :=
    ((Res.nat 4).add hres5).val_unit (by cases e <;> decide)
  refine ⟨hres5, hres6, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hv0val
    · exact hv1val
    · exact hv2val
    · exact hv3val
    · exact hv4val
  · intro i
    fin_cases i
    · exact hshift0
    · exact hshift1
    · exact hshift2
    · exact hshift3
    · exact hshift4
    · exact hshift5

end LaurentSystemGcdPowerOfTwo.ResidueChart
