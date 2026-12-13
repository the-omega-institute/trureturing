/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rooted count comparisons for the chain replacement in Conjecture 1. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GluingCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict comparisons between rooted attachment counts for the chain replacements. -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open UnicyclicMinimization

private def triangular (p : ℚ) : ℚ := p * (p + 1) / 2

/-- The two-leaf fork has one fewer root-avoiding set than the
triangular count. -/
private def penalty (p : ℕ) : ℚ := if p = 2 then 1 else 0

private def armRooted (l p : ℕ) : ℚ := l + 1 + triangular p

private def armAvoiding (l p : ℕ) : ℚ :=
  triangular l + (l + 1) * triangular p - penalty p

private theorem mass_le_triangular (p : ℕ) : (p : ℚ) ≤ triangular p := by
  cases p with
  | zero => norm_num [triangular]
  | succ p =>
    push_cast
    dsimp [triangular]
    have h : (0 : ℚ) ≤ p := Nat.cast_nonneg _
    nlinarith only [mul_nonneg h h, h]

private theorem three_halves_mass_le_triangular {p : ℕ} (hp : 2 ≤ p) :
    3 * (p : ℚ) / 2 ≤ triangular p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) ≤ p := Nat.cast_nonneg _
  dsimp [triangular]
  nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp')]

private theorem penalty_bounds (p : ℕ) : 0 ≤ penalty p ∧ penalty p ≤ 1 := by
  unfold penalty
  split <;> norm_num

private theorem merge_branches {u v p q : ℕ} {R : ℚ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ R) (hRp : triangular p ≤ R - 1) (hRq : triangular q ≤ R - 1) :
    R * armRooted (u + v) (p + q) + armAvoiding (u + v) (p + q) <
      R * armRooted u p * armRooted v q + armAvoiding u p + armAvoiding v q := by
  have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hv' : (1 : ℚ) ≤ v := by exact_mod_cast hv
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hu0 : (0 : ℚ) ≤ u := by positivity
  have hv0 : (0 : ℚ) ≤ v := by positivity
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hR1 : 0 ≤ R - 1 := by linarith
  have hpx := mass_le_triangular p
  have hqy := mass_le_triangular q
  let x := triangular (p : ℚ)
  let y := triangular (q : ℚ)
  change (p : ℚ) ≤ x at hpx
  change (q : ℚ) ≤ y at hqy
  change x ≤ R - 1 at hRp
  change y ≤ R - 1 at hRq
  have hx0 : 0 ≤ x := hp0.trans hpx
  have hy0 : 0 ≤ y := hq0.trans hqy
  have hpq : (p : ℚ) * q ≤ x * y := mul_le_mul hpx hqy hq0 hx0
  have huPay : 0 ≤ (u : ℚ) * ((R - 1) * y - (p : ℚ) * q) :=
    mul_nonneg hu0 (sub_nonneg.mpr (hpq.trans (mul_le_mul_of_nonneg_right hRp hy0)))
  have hvPay : 0 ≤ (v : ℚ) * ((R - 1) * x - (p : ℚ) * q) := by
    apply mul_nonneg hv0
    rw [mul_comm (R - 1) x]
    exact sub_nonneg.mpr (hpq.trans (mul_le_mul_of_nonneg_left hRq hx0))
  have huv : (1 : ℚ) ≤ (u : ℚ) * v := by
    simpa using mul_le_mul hu' hv' (show (0 : ℚ) ≤ 1 by norm_num) hu0
  have hUV : 2 ≤ (R - 1) * ((u : ℚ) * v) := by
    have h := mul_le_mul_of_nonneg_left huv hR1
    linarith
  have hdiff :
      (R * armRooted u p * armRooted v q + armAvoiding u p + armAvoiding v q) -
        (R * armRooted (u + v) (p + q) + armAvoiding (u + v) (p + q)) =
      (R - 1) * ((u : ℚ) * v) +
        u * ((R - 1) * y - (p : ℚ) * q) + v * ((R - 1) * x - (p : ℚ) * q) +
        R * (x * y) - (1 + R) * ((p : ℚ) * q) -
        penalty p - penalty q + penalty (p + q) := by
    dsimp [armRooted, armAvoiding, x, y, triangular]
    push_cast
    ring
  apply sub_pos.mp
  rw [hdiff]
  by_cases hsmall : p = 1 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := hsmall
    norm_num [x, y, triangular, penalty] at *
    linarith only [hUV, huPay, hvPay]
  · have hxy : 3 * ((p : ℚ) * q) / 2 ≤ x * y := by
      by_cases hp2 : 2 ≤ p
      · have h := mul_le_mul (three_halves_mass_le_triangular hp2) hqy hq0 hx0
        linarith only [h]
      · have hq2 : 2 ≤ q := by omega
        have h := mul_le_mul hpx (three_halves_mass_le_triangular hq2)
          (by linarith only [hq0]) hx0
        linarith only [h]
    have hRest : 0 < R * (x * y) - (1 + R) * ((p : ℚ) * q) := by
      have h₁ := mul_le_mul_of_nonneg_left hxy hR0
      have h₂ := mul_pos (show 0 < R / 2 - 1 by linarith)
        (show 0 < (p : ℚ) * q by positivity)
      linarith only [h₁, h₂]
    linarith only [hUV, huPay, hvPay, hRest, (penalty_bounds p).2,
      (penalty_bounds q).2, (penalty_bounds (p + q)).1]

private theorem move_internal_gadget {l p d : ℕ} {R : ℚ}
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hR : 3 ≤ R) (hRp : triangular p ≤ R - 1) :
    R * armRooted l (p + d) + armAvoiding l (p + d) <
      R * armRooted l p * armRooted 0 d + armAvoiding l p + armAvoiding 0 d := by
  have hl' : (1 : ℚ) ≤ l := by exact_mod_cast hl
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hl0 : (0 : ℚ) ≤ l := by positivity
  have hd0 : (0 : ℚ) ≤ d := by positivity
  have hR0 : 0 ≤ R := by linarith
  let x := triangular (p : ℚ)
  let a : ℚ := (p : ℚ) + 1
  let A : ℚ := R * ((l : ℚ) + x) - l
  let B : ℚ := (R - a) * ((l : ℚ) + 1) + R * (x - a) + 1
  have hx : 1 ≤ x := (by exact_mod_cast hp : (1 : ℚ) ≤ p).trans (mass_le_triangular p)
  have hA : 5 ≤ A := by
    have h₁ := mul_nonneg (show 0 ≤ R - 1 by linarith) (sub_nonneg.mpr hl')
    have h₂ := mul_le_mul hR hx (by norm_num : (0 : ℚ) ≤ 1) hR0
    dsimp [A]
    linarith only [h₁, h₂, hR]
  have hBlarge (hp2 : 2 ≤ p) : 3 ≤ B := by
    have hp2' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    have hxlarge : a ≤ x := by
      have h := three_halves_mass_le_triangular hp2
      change _ ≤ x at h
      dsimp [a]
      linarith only [h, hp2']
    change x ≤ R - 1 at hRp
    have h₁ := mul_le_mul (show 1 ≤ R - a by linarith) (show 2 ≤ (l : ℚ) + 1 by linarith)
      (by norm_num : (0 : ℚ) ≤ 2) (by linarith : 0 ≤ R - a)
    have h₂ := mul_nonneg hR0 (sub_nonneg.mpr hxlarge)
    dsimp [B]
    linarith only [h₁, h₂]
  have hB : 0 ≤ B := by
    by_cases hp1 : p = 1
    · have h := mul_le_mul (show 1 ≤ R - 2 by linarith) hl'
        (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ R - 2)
      simp only [B, a, x, hp1, Nat.cast_one]
      norm_num [triangular]
      linarith only [h]
    · have h := hBlarge (by omega)
      linarith
  have hdiff :
      (R * armRooted l p * armRooted 0 d + armAvoiding l p + armAvoiding 0 d) -
        (R * armRooted l (p + d) + armAvoiding l (p + d)) =
      triangular ((d : ℚ) - 1) * A + d * B - penalty p - penalty d + penalty (p + d) := by
    dsimp [A, B, a, x, armRooted, armAvoiding, triangular]
    push_cast
    ring
  apply sub_pos.mp
  rw [hdiff]
  by_cases hd1 : d = 1
  · by_cases hp1 : p = 1
    · subst d
      subst p
      norm_num [triangular, penalty]
      linarith only [hB]
    · have h := hBlarge (by omega)
      subst d
      norm_num [triangular, show penalty 1 = 0 by decide] at ⊢
      linarith only [h, (penalty_bounds p).2, (penalty_bounds (p + 1)).1]
  · have hd2 : 2 ≤ d := by omega
    have hd2' : (2 : ℚ) ≤ d := by exact_mod_cast hd2
    have hchoose : 1 ≤ triangular ((d : ℚ) - 1) := by
      have h := mul_le_mul (show 1 ≤ (d : ℚ) - 1 by linarith) hd2'
        (by norm_num : (0 : ℚ) ≤ 2) (by linarith : 0 ≤ (d : ℚ) - 1)
      dsimp [triangular]
      linarith only [h]
    have h₁ := mul_le_mul hchoose hA (by norm_num : (0 : ℚ) ≤ 5)
      (show 0 ≤ triangular ((d : ℚ) - 1) by linarith)
    have h₂ := mul_nonneg hd0 hB
    linarith only [h₁, h₂, (penalty_bounds p).2, (penalty_bounds d).2,
      (penalty_bounds (p + d)).1]

private abbrev Arm := ℕ × ℕ

private def armLength (a : Arm) : ℚ := a.1
private def armMass (a : Arm) : ℚ := a.2
private def armTriangle (a : Arm) : ℚ := triangular (armMass a)
private def armExcess (a : Arm) : ℚ := armTriangle a + armLength a

private def total (f : Arm → ℚ) : List Arm → ℚ
  | [] => 0
  | a :: rest => f a + total f rest

private def pairs (f : Arm → ℚ) : List Arm → ℚ
  | [] => 0
  | a :: rest => f a * total f rest + pairs f rest

private def subsets (f : Arm → ℚ) : List Arm → ℚ
  | [] => 1
  | a :: rest => (1 + f a) * subsets f rest

private def higher (f : Arm → ℚ) (arms : List Arm) : ℚ :=
  subsets f arms - 1 - total f arms - pairs f arms

private theorem total_mono {f g : Arm → ℚ} {arms : List Arm}
    (h : ∀ a ∈ arms, f a ≤ g a) : total f arms ≤ total g arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem total_zero (arms : List Arm) : total (fun _ => 0) arms = 0 := by
  induction arms <;> simp_all [total]

private theorem total_nonneg {f : Arm → ℚ} {arms : List Arm}
    (h : ∀ a ∈ arms, 0 ≤ f a) : 0 ≤ total f arms := by
  simpa only [total_zero] using total_mono h

private theorem total_add (f g : Arm → ℚ) (arms : List Arm) :
    total (fun a => f a + g a) arms = total f arms + total g arms := by
  induction arms with
  | nil => simp [total]
  | cons a rest ih => simp only [total, ih]; ring

private theorem pairs_mono {f g : Arm → ℚ} {arms : List Arm}
    (hf : ∀ a ∈ arms, 0 ≤ f a) (h : ∀ a ∈ arms, f a ≤ g a) :
    pairs f arms ≤ pairs g arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    apply add_le_add _ (ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
      (fun b hb => h b (List.mem_cons_of_mem a hb)))
    exact mul_le_mul (h a List.mem_cons_self)
      (total_mono fun b hb => h b (List.mem_cons_of_mem a hb))
      (total_nonneg fun b hb => hf b (List.mem_cons_of_mem a hb))
      ((hf a List.mem_cons_self).trans (h a List.mem_cons_self))

private theorem pairs_nonneg {f : Arm → ℚ} {arms : List Arm}
    (h : ∀ a ∈ arms, 0 ≤ f a) : 0 ≤ pairs f arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    exact add_nonneg (mul_nonneg (h a List.mem_cons_self)
      (total_nonneg fun b hb => h b (List.mem_cons_of_mem a hb)))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem higher_nonneg {f : Arm → ℚ} {arms : List Arm}
    (hf : ∀ a ∈ arms, 0 ≤ f a) : 0 ≤ higher f arms := by
  induction arms with
  | nil => norm_num [higher, subsets, total, pairs]
  | cons a rest ih =>
    have htail : ∀ b ∈ rest, 0 ≤ f b := fun b hb => hf b (List.mem_cons_of_mem a hb)
    have hp := pairs_nonneg htail
    have hh := ih htail
    have h : higher f (a :: rest) =
        higher f rest + f a * (subsets f rest - 1 - total f rest) := by
      simp only [higher, subsets, total, pairs]
      ring
    rw [h]
    exact add_nonneg hh (mul_nonneg (hf a List.mem_cons_self) (by
      dsimp [higher] at hh
      linarith only [hh, hp]))

private theorem triangular_total_mass (t : ℚ) (arms : List Arm) :
    triangular (t + total armMass arms) =
      triangular t + total armTriangle arms + t * total armMass arms + pairs armMass arms := by
  induction arms generalizing t with
  | nil => simp [total, pairs]
  | cons a rest ih =>
    rw [total, ← add_assoc, ih]
    simp only [total, pairs, armTriangle, triangular]
    ring

private def totalMass (arms : List Arm) : ℕ := (arms.map Prod.snd).sum

private theorem totalMass_cast (arms : List Arm) : (totalMass arms : ℚ) = total armMass arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    simp only [totalMass, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    rfl

private def blockLower (m t : ℕ) (R Q : ℚ) (arms : List Arm) : ℚ :=
  let X := triangular ((t : ℚ) + m)
  let A₀ := R + (R + 1) * X
  let A₁ := 1 + X + (R - 1) * Q
  let A₂ := Q + R - 1
  total (fun a => armAvoiding a.1 a.2) arms + A₀ + A₁ * total armExcess arms +
    A₂ * pairs armExcess arms + R * higher armExcess arms

private def blockReplacement (m t : ℕ) (R : ℚ) (arms : List Arm) : ℚ :=
  let D := (m : ℚ) + total armLength arms
  let P := triangular ((t : ℚ) + total armMass arms)
  triangular D + R * (D + 1) + (D + 1 + R) * P - penalty (t + totalMass arms)

private def blockDifference (m t : ℕ) (R Q : ℚ) (arms : List Arm) : ℚ :=
  blockLower m t R Q arms - blockReplacement m t R arms

private theorem block_mass_step {m t p : ℕ} {R Q : ℚ} {arms : List Arm}
    (hm : 1 ≤ m) (hmt : 2 ≤ m + t) (hQ : (m : ℚ) + t ≤ Q) (hR : 2 ≤ R)
    (hp : 1 ≤ p) (harms : ∀ a ∈ arms, a.1 = 0) :
    blockDifference m t R Q ((0, p) :: arms) ≤ blockDifference m t R Q ((0, p + 1) :: arms) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have ht : (0 : ℚ) ≤ t := by positivity
  let X := triangular ((t : ℚ) + m)
  let A₂ := Q + R - 1
  let C := (m : ℚ) + 1 + R
  let B := X - m + (R - 1) * (Q - 1)
  let a : ℚ := (p : ℚ) + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; linarith
  have ha : 2 ≤ a := by dsimp [a]; linarith
  have hlength : total armLength arms = 0 := by
    have h : ∀ b ∈ arms, armLength b = 0 := by
      intro b hb
      simp [armLength, harms b hb]
    exact le_antisymm (by simpa only [total_zero] using total_mono (fun b hb => (h b hb).le))
      (total_nonneg fun b hb => (h b hb).ge)
  have hmass : 0 ≤ total armMass arms := total_nonneg fun _ _ => Nat.cast_nonneg _
  have htri : total armMass arms ≤ total armExcess arms :=
    total_mono fun b _ =>
      (mass_le_triangular b.2).trans (le_add_of_nonneg_right (Nat.cast_nonneg b.1))
  have hmassPay : C * total armMass arms ≤ (a * A₂) * total armExcess arms := by
    have h₁ := mul_le_mul_of_nonneg_right ha hA₂
    have h₂ : C ≤ a * A₂ := by dsimp [C, A₂] at *; linarith only [h₁, hm', ht, hQ, hR]
    exact mul_le_mul h₂ htri hmass (hC.trans h₂)
  have hE : 0 ≤ subsets armExcess arms - 1 - total armExcess arms := by
    have hnonneg : ∀ b ∈ arms, 0 ≤ armExcess b := fun b _ =>
      (Nat.cast_nonneg b.2).trans ((mass_le_triangular b.2).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg b.1)))
    have h₁ := pairs_nonneg hnonneg
    have h₂ := higher_nonneg hnonneg
    dsimp [higher] at h₂
    linarith only [h₁, h₂]
  have hhighPay : 0 ≤ R * a * (subsets armExcess arms - 1 - total armExcess arms) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hE
  have hmargin : 2 ≤ 2 * (X - m) - ((m : ℚ) + 1) * t := by
    have h₁ := mul_nonneg (show 0 ≤ (m : ℚ) - 1 by linarith) ht
    have h₂ : 0 ≤ triangular (t : ℚ) := (Nat.cast_nonneg t).trans (mass_le_triangular t)
    have h₃ : 2 ≤ (m : ℚ) * ((m : ℚ) - 1) + 2 * triangular (t : ℚ) := by
      by_cases hm2 : 2 ≤ m
      · have hm2' : (2 : ℚ) ≤ m := by exact_mod_cast hm2
        have h := mul_le_mul hm2' (show 1 ≤ (m : ℚ) - 1 by linarith)
          (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ (m : ℚ))
        linarith only [h, h₂]
      · have ht1 : 1 ≤ t := by omega
        have ht1' : (1 : ℚ) ≤ t := by exact_mod_cast ht1
        have h := mass_le_triangular t
        have hm0 := mul_nonneg (Nat.cast_nonneg (α := ℚ) m)
          (show 0 ≤ (m : ℚ) - 1 by linarith)
        linarith only [h, ht1', hm0]
    dsimp [X, triangular] at *
    linarith only [h₁, h₃]
  have houtside : R * (t : ℚ) ≤ 2 * (R - 1) * (Q - 1) := by
    apply mul_le_mul _ _ ht (by linarith)
    · linarith
    · linarith
  have hB : 2 ≤ 2 * B - C * t := by
    dsimp [B, C]
    linarith only [hmargin, houtside]
  have hhead : 2 ≤ a * B - C * t := by
    have hb0 : 0 ≤ B := by linarith only [hB, mul_nonneg hC ht]
    have h := mul_le_mul_of_nonneg_right ha hb0
    linarith only [h, hB]
  have hdiff :
      blockDifference m t R Q ((0, p + 1) :: arms) -
        blockDifference m t R Q ((0, p) :: arms) =
      a * B - C * t + (a * A₂ * total armExcess arms - C * total armMass arms) +
        R * a * (subsets armExcess arms - 1 - total armExcess arms) +
        penalty p - penalty (p + 1) +
        penalty (t + totalMass ((0, p + 1) :: arms)) -
        penalty (t + totalMass ((0, p) :: arms)) := by
    simp only [blockDifference, blockLower, blockReplacement, higher, pairs, subsets, total,
      armExcess, armTriangle, armLength, armMass, armAvoiding,
      Nat.cast_zero, Nat.cast_add, Nat.cast_one, hlength]
    dsimp [a, B, C, A₂, X, triangular]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  linarith only [hhead, hmassPay, hhighPay, (penalty_bounds p).1,
    (penalty_bounds (p + 1)).2, (penalty_bounds (t + totalMass ((0, p + 1) :: arms))).1,
    (penalty_bounds (t + totalMass ((0, p) :: arms))).2]

private theorem block_length_step {m t l p : ℕ} {R Q : ℚ} {arms : List Arm}
    (hm : 1 ≤ m) (hQ : (m : ℚ) + t ≤ Q) (hR : 2 ≤ R) (hRp : triangular p ≤ R - 1) :
    blockDifference m t R Q ((l, p) :: arms) ≤ blockDifference m t R Q ((l + 1, p) :: arms) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have ht : (0 : ℚ) ≤ t := by positivity
  have hp : (0 : ℚ) ≤ p := by positivity
  let X := triangular ((t : ℚ) + m)
  let A₂ := Q + R - 1
  have hconst : 0 ≤ X - m - triangular (t : ℚ) := by
    have h₁ := mass_le_triangular m
    have h₂ := mul_nonneg ht (Nat.cast_nonneg (α := ℚ) m)
    dsimp [X, triangular] at *
    linarith only [h₁, h₂]
  have hlocal : (t : ℚ) * p ≤ (R - 1) * (Q - 1) := by
    rw [mul_comm (t : ℚ) (p : ℚ)]
    exact mul_le_mul ((mass_le_triangular p).trans hRp) (by linarith) ht (by linarith)
  have hA₂ : 0 ≤ A₂ - 1 := by dsimp [A₂]; linarith
  have hmass : 0 ≤ total armMass arms := total_nonneg fun _ _ => Nat.cast_nonneg _
  have htriangle : total armMass arms ≤ total armTriangle arms :=
    total_mono fun a _ => mass_le_triangular a.2
  have hcross : ((t : ℚ) + p) * total armMass arms ≤ (A₂ - 1) * total armTriangle arms := by
    have h := (mass_le_triangular p).trans hRp
    apply mul_le_mul _ htriangle hmass hA₂
    dsimp [A₂]
    linarith only [hm', hQ, h]
  have hlengthPay : 0 ≤ (A₂ - 1) * total armLength arms :=
    mul_nonneg hA₂ (total_nonneg fun _ _ => Nat.cast_nonneg _)
  have hexcess : ∀ a ∈ arms, armMass a ≤ armExcess a := fun a _ =>
    (mass_le_triangular a.2).trans (le_add_of_nonneg_right (Nat.cast_nonneg a.1))
  have hpair : pairs armMass arms ≤ R * (subsets armExcess arms - 1 - total armExcess arms) := by
    have hnonneg : ∀ a ∈ arms, 0 ≤ armMass a := fun _ _ => Nat.cast_nonneg _
    have h₁ := pairs_nonneg hnonneg
    have h₂ := pairs_mono hnonneg hexcess
    have h₃ := higher_nonneg fun a ha => (hnonneg a ha).trans (hexcess a ha)
    dsimp [higher] at h₃
    have hle : pairs armMass arms ≤ subsets armExcess arms - 1 - total armExcess arms := by
      linarith only [h₂, h₃]
    have h := mul_le_mul (show (1 : ℚ) ≤ R by linarith) hle h₁ (by linarith)
    simpa only [one_mul] using h
  have hnew :=
    triangular_total_mass ((t : ℚ) + p) arms
  have htriangleHead :
      triangular ((t : ℚ) + p) = triangular (t : ℚ) + triangular (p : ℚ) + (t : ℚ) * p := by
    unfold triangular
    ring
  rw [htriangleHead] at hnew
  have hdiff :
      blockDifference m t R Q ((l + 1, p) :: arms) -
        blockDifference m t R Q ((l, p) :: arms) =
      X - m - triangular (t : ℚ) + ((R - 1) * (Q - 1) - (t : ℚ) * p) +
        ((A₂ - 1) * total armTriangle arms - ((t : ℚ) + p) * total armMass arms) +
        (A₂ - 1) * total armLength arms +
        (R * (subsets armExcess arms - 1 - total armExcess arms) - pairs armMass arms) := by
    have hpen : totalMass ((l + 1, p) :: arms) = totalMass ((l, p) :: arms) := rfl
    simp only [blockDifference, blockLower, blockReplacement, higher, pairs, subsets, total,
      armExcess, armTriangle, armLength, armMass, armAvoiding,
      Nat.cast_add, Nat.cast_one, hpen]
    rw [← add_assoc (t : ℚ) (p : ℚ), hnew, show
      total armExcess arms = total armTriangle arms + total armLength arms from total_add _ _ _]
    dsimp [X, A₂, triangular]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  linarith only [hconst, hlocal, hcross, hlengthPay, hpair]

private theorem total_perm (f : Arm → ℚ) {xs ys : List Arm} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pairs_perm (f : Arm → ℚ) {xs ys : List Arm} (h : xs.Perm ys) :
    pairs f xs = pairs f ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [pairs, total_perm f h, ih]
  | swap => simp only [pairs, total]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem subsets_perm (f : Arm → ℚ) {xs ys : List Arm} (h : xs.Perm ys) :
    subsets f xs = subsets f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [subsets, ih]
  | swap => simp only [subsets]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem blockDifference_perm (m t : ℕ) (R Q : ℚ) {xs ys : List Arm}
    (h : xs.Perm ys) : blockDifference m t R Q xs = blockDifference m t R Q ys := by
  have hmass : totalMass xs = totalMass ys := by
    apply Nat.cast_injective (R := ℚ)
    simpa only [totalMass_cast] using total_perm armMass h
  simp only [blockDifference, blockLower, blockReplacement, higher, total_perm _ h,
    pairs_perm _ h, subsets_perm _ h, hmass]

/-- Replace the entries in order, moving the current entry to the head to
apply the one-arm estimate. The front records the replacements already made. -/
private theorem replace_arms {α : Type*} (score : List Arm → ℚ)
    (hperm : ∀ {xs ys}, List.Perm xs ys → score xs = score ys)
    (valid : Arm → Prop) (f g : α → Arm) (xs : List α) (front : List Arm)
    (hprefix : ∀ a ∈ front, valid a)
    (hvalid : ∀ i ∈ xs, valid (f i) ∧ valid (g i))
    (hhead : ∀ i ∈ xs, ∀ tail, (∀ a ∈ tail, valid a) →
      score (f i :: tail) ≤ score (g i :: tail)) :
    score (front ++ xs.map f) ≤ score (front ++ xs.map g) := by
  induction xs generalizing front with
  | nil => rfl
  | cons i xs ih =>
    have htail : ∀ a ∈ front ++ xs.map f, valid a := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hprefix a ha
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        exact (hvalid j (List.mem_cons_of_mem i hj)).1
    simp only [List.map_cons]
    calc
      score (front ++ f i :: xs.map f) = score (f i :: (front ++ xs.map f)) :=
        hperm List.perm_middle
      _ ≤ score (g i :: (front ++ xs.map f)) := hhead i List.mem_cons_self _ htail
      _ = score ((front ++ [g i]) ++ xs.map f) := by
        rw [List.append_assoc]
        exact hperm List.perm_middle.symm
      _ ≤ score ((front ++ [g i]) ++ xs.map g) := by
        apply ih
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hprefix a ha
          · obtain rfl := List.mem_singleton.mp ha
            exact (hvalid i List.mem_cons_self).2
        · exact fun j hj => hvalid j (List.mem_cons_of_mem i hj)
        · exact fun j hj => hhead j (List.mem_cons_of_mem i hj)
      _ = score (front ++ g i :: xs.map g) := by rw [List.append_assoc]; rfl

private theorem block_base {m t : ℕ} {R Q : ℚ}
    (hm : 1 ≤ m) (hmt : 2 ≤ m + t) (hQ : (m : ℚ) + t ≤ Q) (hR : 2 ≤ R) :
    0 < blockDifference m t R Q (List.replicate m (0, 1)) := by
  have hone (n : ℕ) (f : Arm → ℚ) :
      total f (List.replicate n (0, 1)) = (n : ℚ) * f (0, 1) := by
    induction n with
    | zero => simp [total]
    | succ n ih => simp only [List.replicate_succ, total, ih, Nat.cast_succ]; ring
  have hpair (n : ℕ) : pairs armExcess (List.replicate n (0, 1)) = triangular ((n : ℚ) - 1) := by
    induction n with
    | zero => norm_num [pairs, triangular]
    | succ n ih =>
      simp only [List.replicate_succ, pairs, ih, hone, Nat.cast_succ]
      norm_num [armExcess, armTriangle, armMass, armLength, triangular]
      ring
  have hn : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hmt' : (2 : ℚ) ≤ (m : ℚ) + t := by exact_mod_cast hmt
  have hh : 0 ≤ higher armExcess (List.replicate m (0, 1)) :=
    higher_nonneg fun a _ => (Nat.cast_nonneg a.2).trans
      ((mass_le_triangular a.2).trans (le_add_of_nonneg_right (Nat.cast_nonneg a.1)))
  have hterm : 0 < (m : ℚ) * ((R - 1) * (Q - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hpairTerm : 0 ≤ (Q + R - 2) * triangular ((m : ℚ) - 1) := by
    apply mul_nonneg (by linarith)
    unfold triangular
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hhighTerm : 0 ≤ R * higher armExcess (List.replicate m (0, 1)) :=
    mul_nonneg (by linarith) hh
  have hdiff :
      blockDifference m t R Q (List.replicate m (0, 1)) =
      (m : ℚ) * ((R - 1) * (Q - 1)) + (Q + R - 2) * triangular ((m : ℚ) - 1) +
        R * higher armExcess (List.replicate m (0, 1)) +
        penalty (t + totalMass (List.replicate m (0, 1))) := by
    simp only [blockDifference, blockLower, blockReplacement, hpair, hone]
    norm_num [armAvoiding, armLength, armMass, armExcess, armTriangle, triangular, penalty]
    ring
  rw [hdiff]
  linarith only [hterm, hpairTerm, hhighTerm,
    (penalty_bounds (t + totalMass (List.replicate m (0, 1)))).1]

private theorem block_comparison {t : ℕ} {R Q : ℚ} (arms : List Arm)
    (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hQ : (arms.length : ℚ) + t ≤ Q) (hR : 2 ≤ R)
    (hchild : ∀ a ∈ arms, 1 ≤ a.2 ∧ triangular (a.2 : ℚ) ≤ R - 1) :
    blockReplacement arms.length t R arms < blockLower arms.length t R Q arms := by
  let m := arms.length
  let score := blockDifference m t R Q
  let base : Arm → Arm := fun _ => (0, 1)
  let zeroLength : Arm → Arm := fun a => (0, a.2)
  have hperm : ∀ {xs ys}, List.Perm xs ys → score xs = score ys :=
    fun h => blockDifference_perm m t R Q h
  have h₀ : 0 < score (arms.map base) := by
    have hmap : arms.map base = List.replicate m (0, 1) := by
      dsimp [base, m]
      induction arms <;> simp_all [List.replicate_succ]
    rw [hmap]
    exact block_base hm hmt hQ hR
  have h₁ : score (arms.map base) ≤ score (arms.map zeroLength) := by
    simpa only [List.nil_append] using
      replace_arms score hperm (fun a => a.1 = 0) base zeroLength arms []
        (by simp) (fun _ _ => ⟨rfl, rfl⟩) (by
          intro i hi tail ht
          have hp := (hchild i hi).1
          change score ((0, 1) :: tail) ≤ score ((0, i.2) :: tail)
          generalize i.2 = p at hp ⊢
          clear hi i
          induction p, hp using Nat.le_induction with
          | base => rfl
          | succ p hp ih =>
            exact ih.trans (block_mass_step hm hmt hQ hR hp ht))
  have h₂ : score (arms.map zeroLength) ≤ score arms := by
    have h : score ([] ++ arms.map zeroLength) ≤ score ([] ++ arms.map id) :=
      replace_arms score hperm (fun _ => True) zeroLength id arms []
        (by simp) (fun _ _ => ⟨trivial, trivial⟩) (by
          intro i hi tail _
          have hp := (hchild i hi).2
          obtain ⟨l, p⟩ := i
          change score ((0, p) :: tail) ≤ score ((l, p) :: tail)
          clear hi
          change triangular (p : ℚ) ≤ R - 1 at hp
          induction l with
          | zero => rfl
          | succ l ih =>
            exact ih.trans (block_length_step hm hQ hR hp))
    simpa only [List.nil_append, List.map_id] using h
  exact sub_pos.mp ((h₀.trans_le h₁).trans_le h₂)

/-- The paper's two-mark lower bound for a block of order `n + 1`. -/
private def twoMarkBound (n : ℕ) : ℕ := 1 + n * n / 4

private theorem le_twoMarkBound (n : ℕ) : n ≤ twoMarkBound n := by
  obtain _ | _ | n := n
  · decide
  · decide
  · have h : (n + 1) * 4 ≤ (n + 2) * (n + 2) := by nlinarith
    have hdiv := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h
    change n + 2 ≤ twoMarkBound (n + 2)
    unfold twoMarkBound
    omega

private structure HasArmCounts {V : Type*} (G : SimpleGraph V) (r : V) (l p : ℕ) : Prop where
  rooted : (rootedCount G r : ℚ) = armRooted l p
  avoiding : (connectedSetsCard G (fun S => r ∉ S) : ℚ) = armAvoiding l p

/-- At a cut with two attached pieces, the second piece is either a branch
or a gadget already at the cut. The remainder of the graph is shared. -/
private theorem cut_replacement_count
    {W A B C Y X X' : Type*} [Finite Y] [Finite X] [Finite X']
    (outside : SimpleGraph W) (first : SimpleGraph A) (second : SimpleGraph B)
    (replacement : SimpleGraph C)
    (inner : OnePoint W A Y) (old : OnePoint Y B X) (new : OnePoint W C X')
    (hOld : old.a = inner.left inner.a) (hNew : new.a = inner.a)
    {u v p q : ℕ} (hu : 1 ≤ u) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hfirst : HasArmCounts first inner.b u p) (hsecond : HasArmCounts second old.b v q)
    (hreplacement : HasArmCounts replacement new.b (u + v) (p + q))
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : v ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph (inner.graph outside first) second) := by
  let R : ℚ := rootedCount outside inner.a
  have hwithRoot := inner.rootedCount_root outside first
  have hwithoutRoot :
      connectedSetsCard (inner.graph outside first) (fun S => old.a ∉ S) =
        connectedSetsCard outside (fun S => inner.a ∉ S) +
          connectedSetsCard first (fun S => inner.b ∉ S) := by
    have hsplit := connectedSetsCard_partition (inner.graph outside first) (fun _ => True)
      (fun S => inner.left inner.a ∈ S)
    rw [← connectedSetCount_eq, inner.connectedSetCount_graph outside first] at hsplit
    have h₁ : connectedSetsCard (inner.graph outside first)
        (fun S => True ∧ inner.left inner.a ∈ S) =
          rootedCount (inner.graph outside first) (inner.left inner.a) :=
      connectedSetsCard_congr (fun _ => by simp)
    have h₂ : connectedSetsCard (inner.graph outside first)
        (fun S => True ∧ inner.left inner.a ∉ S) =
          connectedSetsCard (inner.graph outside first) (fun S => old.a ∉ S) :=
      connectedSetsCard_congr (fun _ => by rw [hOld, true_and])
    rw [h₁, h₂, hwithRoot] at hsplit
    omega
  have hOldCount := old.connectedSetCount_graph (inner.graph outside first) second
  rw [hwithoutRoot, hOld, hwithRoot] at hOldCount
  rw [hOldCount, new.connectedSetCount_graph outside replacement, hNew]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  rw [hfirst.rooted, hfirst.avoiding, hsecond.rooted, hsecond.avoiding,
    hreplacement.rooted, hreplacement.avoiding]
  change R * armRooted (u + v) (p + q) + _ + armAvoiding (u + v) (p + q) <
    R * armRooted u p * armRooted v q + (_ + armAvoiding u p) + armAvoiding v q
  by_cases hv : v = 0
  · subst v
    simp only [Nat.add_zero]
    have h := move_internal_gadget hu hp hq hR hRp
    linarith only [h]
  · have h := merge_branches hu (by omega : 1 ≤ v) hp hq hR hRp (hRq hv)
    linarith only [h]

/-- A one-point block replacement strictly decreases the total once the old
block's marked-set expansion supplies the lower bound. -/
private theorem block_replacement_count
    {W B C X X' : Type*} [Finite X] [Finite X']
    (outside : SimpleGraph W) (blockWithArms : SimpleGraph B) (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (arms : List Arm) {t : ℕ} (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + (arms.map Prod.fst).sum) (t + totalMass arms))
    (hbound : blockLower arms.length t (rootedCount outside old.a)
        (twoMarkBound (arms.length + t)) arms ≤
      (rootedCount outside old.a : ℚ) * (rootedCount blockWithArms old.b : ℚ) +
        (connectedSetsCard blockWithArms (fun S => old.b ∉ S) : ℚ)) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside blockWithArms) := by
  have hQ : (arms.length : ℚ) + t ≤ (twoMarkBound (arms.length + t) : ℚ) := by
    exact_mod_cast le_twoMarkBound (arms.length + t)
  have h := (block_comparison arms hm hmt hQ hR hchild).trans_le hbound
  have hlens : ((arms.map Prod.fst).sum : ℚ) = total armLength arms := by
    clear h hbound hcounts hR hchild hm hmt hQ
    induction arms with
    | nil => rfl
    | cons a rest ih =>
      simpa only [List.map_cons, List.sum_cons, Nat.cast_add, total, armLength] using
        congrArg ((a.1 : ℚ) + ·) ih
  simp only [blockReplacement] at h
  rw [new.connectedSetCount_graph outside replacement,
    old.connectedSetCount_graph outside blockWithArms, hRoot]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  rw [hcounts.rooted, hcounts.avoiding]
  simp only [armRooted, armAvoiding, Nat.cast_add, hlens, totalMass_cast]
  linarith only [h]

end D5.S3.Combinatorics.Graph.CutVertexChains
