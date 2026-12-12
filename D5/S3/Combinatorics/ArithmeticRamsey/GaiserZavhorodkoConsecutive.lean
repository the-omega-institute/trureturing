/- GID: D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoConsecutive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoConsecutive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least forcing endpoint for l + 1 additive and l reciprocal summands is 3l(l + 1) for every l at least 5. -/

module

public import D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoThree
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Consecutive arities in Gaiser–Zavhorodko Open Problem 5.2

For the lower bound, use a red interval and separate blue denominators 1 and 2
from the large blue denominators. For the upper bound, repeated entries force a
least red integer, and reciprocal differences among smaller blue denominators
supply the red entries of an additive solution. See arXiv:2612.02949v1, §5. -/

namespace GaiserZavhorodko

private def HasBlueConsecutive (l n : ℕ) (colour : ℕ → Bool) : Prop :=
  ∃ (u : List ℕ) (v : ℕ), u.length = l ∧
    (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
    (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v

-- The pair gives 1 / a - 1 / b = 1 / D, in a form without natural subtraction.
private def Gap (m D : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < m ∧ a * b + D * a = D * b

private theorem gapTwice {m x : ℕ} (hx : 0 < x) (hm : 2 * x < m) :
    Gap m (2 * x) := by
  exact ⟨x, 2 * x, hx, by omega, hm, by ring⟩

private theorem gapOfEvenDifference {m D : ℕ} (hm : 6 ≤ m) (hD : Gap m D)
    (hmin : m + 4 ≤ D) (hmax : D - m - 2 < m) (hparity : D % 2 = m % 2) :
    ∃ D u v, Gap m D ∧ Gap m u ∧ Gap m v ∧ D = m + u + v ∧ D ≤ 3 * m := by
  let t := (D - m - 2) / 2
  have ht : 2 * t = D - m - 2 := by dsimp [t]; omega
  refine ⟨D, 2, 2 * t, hD, ?_, gapTwice (by omega) (by omega), by omega, by omega⟩
  exact gapTwice (x := 1) (by decide) (by omega)

private theorem consecutiveProductEven (a : ℕ) : (a * (a + 1)) % 2 = 0 := by
  rw [Nat.mul_mod]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with h | h
  · simp [h]
  · have h' : (a + 1) % 2 = 0 := by omega
    simp [h']

private theorem evenGaps {m : ℕ} (hm : 6 ≤ m) (heven : m % 2 = 0) :
    ∃ D u v, Gap m D ∧ Gap m u ∧ Gap m v ∧ D = m + u + v ∧ D ≤ 3 * m := by
  have hex : ∃ a : ℕ, m + 4 ≤ a * (a + 1) := by
    use m + 4
    simp
  let a := Nat.find hex
  have hlarge : m + 4 ≤ a * (a + 1) := Nat.find_spec hex
  have ha : 3 ≤ a := by
    by_contra h
    have ha' : a ≤ 2 := by omega
    have := Nat.mul_le_mul ha' (show a + 1 ≤ 3 by omega)
    omega
  have hprev : (a - 1) * a < m + 4 := by
    have h := Nat.find_min hex (show a - 1 < a by omega)
    rw [show a - 1 + 1 = a by omega] at h
    omega
  have hprevEven : ((a - 1) * a) % 2 = 0 := by
    simpa only [show a - 1 + 1 = a by omega] using consecutiveProductEven (a - 1)
  have hprevBound : (a - 1) * a ≤ m + 2 := by omega
  have hstep : a * (a + 1) = (a - 1) * a + 2 * a := by
    calc
      a * (a + 1) = (a - 1 + 2) * a := by rw [show a - 1 + 2 = a + 1 by omega, Nat.mul_comm]
      _ = _ := by ring
  have hbounds : a + 1 < m ∧ a * (a + 1) - m - 2 < m := by
    by_cases h : a = 3
    · rw [h] at hlarge ⊢
      norm_num at hlarge ⊢
      omega
    · have hmul := Nat.mul_le_mul_right a (show 3 ≤ a - 1 by omega)
      omega
  apply gapOfEvenDifference hm ⟨a, a + 1, by omega, by omega, hbounds.1, by ring⟩
    hlarge hbounds.2
  rw [consecutiveProductEven, heven]

private theorem oddProductOdd {r : ℕ} (hr : r % 2 = 1) : (r * (r + 2)) % 2 = 1 := by
  have hr' : (r + 2) % 2 = 1 := by omega
  rw [Nat.mul_mod, hr, hr']

private theorem oddGaps {m : ℕ} (hm : 17 ≤ m) (hodd : m % 2 = 1) :
    ∃ D u v, Gap m D ∧ Gap m u ∧ Gap m v ∧ D = m + u + v ∧ D ≤ 3 * m := by
  have hex : ∃ j : ℕ, m + 4 ≤ (2 * j + 1) * (2 * j + 1 + 2) := by
    use m + 4
    simpa using Nat.mul_le_mul (show m + 4 ≤ 2 * (m + 4) + 1 by omega)
      (show 1 ≤ 2 * (m + 4) + 1 + 2 by omega)
  let j := Nat.find hex
  let r := 2 * j + 1
  have hlarge : m + 4 ≤ r * (r + 2) := Nat.find_spec hex
  have hrOdd : r % 2 = 1 := by dsimp [r]; omega
  have hr : 5 ≤ r := by
    by_contra h
    have := Nat.mul_le_mul (show r ≤ 3 by omega) (show r + 2 ≤ 5 by omega)
    omega
  have hprev : (r - 2) * r < m + 4 := by
    have hj : j - 1 < j := by dsimp [r] at hr; omega
    have h := Nat.find_min hex hj
    rw [show 2 * (j - 1) + 1 = r - 2 by dsimp [r]; omega,
      show r - 2 + 2 = r by omega] at h
    omega
  have hprevOdd : ((r - 2) * r) % 2 = 1 := by
    simpa only [show r - 2 + 2 = r by omega] using oddProductOdd (r := r - 2) (by omega)
  have hprevBound : (r - 2) * r ≤ m + 2 := by omega
  have hstep : r * (r + 2) = (r - 2) * r + 4 * r := by
    calc
      r * (r + 2) = (r - 2 + 4) * r := by rw [show r - 2 + 4 = r + 2 by omega, Nat.mul_comm]
      _ = _ := by ring
  have hbounds : 2 * r + 4 < m ∧ r * (r + 2) - m - 2 < m := by
    by_cases h : r = 5
    · rw [h] at hlarge ⊢
      norm_num at hlarge ⊢
      omega
    · have hmul := Nat.mul_le_mul_right r (show 5 ≤ r - 2 by omega)
      omega
  apply gapOfEvenDifference (by omega)
    ⟨2 * r, 2 * r + 4, by omega, by omega, hbounds.1, by ring⟩ hlarge hbounds.2
  rw [oddProductOdd hrOdd, hodd]

private theorem consecutiveGaps {m : ℕ} (hm : 6 ≤ m) :
    ∃ D u v, Gap m D ∧ Gap m u ∧ Gap m v ∧ D = m + u + v ∧ D ≤ 3 * m := by
  by_cases heven : m % 2 = 0
  · exact evenGaps hm heven
  have hodd : m % 2 = 1 := by omega
  by_cases hlarge : 17 ≤ m
  · exact oddGaps hlarge hodd
  have hsmall : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl
  · exact ⟨12, 2, 3, ⟨4, 6, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 6, by decide⟩, by decide⟩
  · exact ⟨20, 3, 8, ⟨4, 5, by decide⟩, ⟨2, 6, by decide⟩, ⟨4, 8, by decide⟩, by decide⟩
  · exact ⟨15, 2, 2, ⟨6, 10, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, by decide⟩
  · exact ⟨18, 2, 3, ⟨6, 9, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 6, by decide⟩, by decide⟩
  · exact ⟨20, 2, 3, ⟨4, 5, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 6, by decide⟩, by decide⟩

private theorem blueBlocks {l n p q a b v : ℕ} {colour : ℕ → Bool}
    (ha : InColour n colour false a) (hb : InColour n colour false b)
    (hv : InColour n colour false v) (hlen : p + q = l)
    (hsum : (p : ℚ) / a + (q : ℚ) / b = 1 / v) : HasBlueConsecutive l n colour := by
  refine ⟨List.replicate p a ++ List.replicate q b, v, by simpa using hlen, ?_, ?_, hv⟩
  · simpa [List.map_append, List.sum_append, nsmul_eq_mul, div_eq_mul_inv] using hsum
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simpa [List.eq_of_mem_replicate hx] using ha
    · simpa [List.eq_of_mem_replicate hx] using hb

private theorem copies_div_mul {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    (p : ℚ) / ((d * p : ℕ) : ℚ) = 1 / (d : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  push_cast
  field_simp

private theorem pairReciprocal {a b d : ℕ} (ha : 0 < a) (hab : a < b)
    (heq : a * b + d * a = d * b) : 0 < d ∧ (1 : ℚ) / b + 1 / d = 1 / a := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hpos := Nat.mul_pos ha hb
    simp [hd0] at heq
    omega
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hq : (a : ℚ) * b + (d : ℚ) * a = (d : ℚ) * b := by exact_mod_cast heq
  refine ⟨hd, ?_⟩
  field_simp
  nlinarith only [hq]

private theorem upperConsecutive {l : ℕ} (hl : 5 ≤ l) :
    ∀ colour : ℕ → Bool, HasRed (l + 1) (3 * (l + 1) * l) colour ∨
      HasBlueConsecutive l (3 * (l + 1) * l) colour := by
  classical
  intro colour
  by_contra h
  let N := 3 * (l + 1) * l
  let R := InColour N colour true
  let B := InColour N colour false
  have avoidR : ¬ HasRed (l + 1) N colour := fun hr => h (Or.inl hr)
  have avoidB : ¬ HasBlueConsecutive l N colour := fun hb => h (Or.inr hb)
  have hlN : l ≤ N := by
    simpa [N] using Nat.mul_le_mul_right l (show 1 ≤ 3 * (l + 1) by omega)
  have productBound {a b : ℕ} (ha : a ≤ 3 * (l + 1)) (hb : b ≤ l) : a * b ≤ N :=
    Nat.mul_le_mul ha hb
  have colourCases {x : ℕ} (hx : 0 < x) (hN : x ≤ N) : R x ∨ B x := by
    cases hc : colour x
    · exact Or.inr ⟨hx, hN, hc⟩
    · exact Or.inl ⟨hx, hN, hc⟩
  have disjoint {x : ℕ} (hr : R x) (hb : B x) : False :=
    Bool.noConfusion (hr.2.2.symm.trans hb.2.2)
  have redMultiple {a : ℕ} (ha : R a) (hN : (l + 1) * a ≤ N) : B ((l + 1) * a) := by
    apply (colourCases (by have := ha.1; positivity) hN).resolve_left
    intro ht
    exact avoidR ⟨List.replicate (l + 1) a, _, by simp, by simp, by
      intro x hx
      rwa [List.eq_of_mem_replicate hx], ht⟩
  have blueMultiple {a : ℕ} (ha : B a) (hN : l * a ≤ N) : R (l * a) := by
    apply (colourCases (by have := ha.1; positivity) hN).resolve_right
    intro ht
    apply avoidB (blueBlocks ht ht ha (p := l) (q := 0) (by simp) ?_)
    simpa only [Nat.cast_zero, zero_div, add_zero, Nat.mul_comm] using
      (copies_div_mul (p := l) (d := a) (by omega) ha.1)
  have forcePair {a b D : ℕ} (ha : B a) (hb : B b) (hab : a < b)
      (he : a * b + D * a = D * b) (hN : D * (l - 1) ≤ N) : R (D * (l - 1)) := by
    obtain ⟨hD, hrecip⟩ := pairReciprocal ha.1 hab he
    apply (colourCases (Nat.mul_pos hD (by omega)) hN).resolve_right
    intro ht
    apply avoidB (blueBlocks hb ht ha (p := 1) (q := l - 1) (by omega) ?_)
    rw [copies_div_mul (by omega) hD]
    simpa using hrecip
  have blueSmall {a : ℕ} (ha : 0 < a) (ha3 : a ≤ 3) : B a := by
    apply (colourCases ha (by omega)).resolve_left
    intro hra
    have hka : (l + 1) * a ≤ 3 * (l + 1) := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (l + 1) ha3
    have hla : l * a ≤ 3 * (l + 1) := by
      simpa only [Nat.mul_comm 3 (l + 1)] using Nat.mul_le_mul (show l ≤ l + 1 by omega) ha3
    have hbka := redMultiple hra (by simpa using productBound hka (show 1 ≤ l by omega))
    have htop : l * ((l + 1) * a) ≤ N := by
      simpa only [Nat.mul_comm l ((l + 1) * a)] using productBound hka le_rfl
    have hrtop := blueMultiple hbka htop
    have hbla : B (l * a) := by
      apply (colourCases (by positivity) (by simpa using productBound hla (show 1 ≤ l by omega))).resolve_left
      intro hrla
      have ht : (l + 1) * (l * a) = l * ((l + 1) * a) := by ac_rfl
      exact disjoint hrtop (ht ▸ redMultiple hrla (ht.symm ▸ htop))
    have hrlla := blueMultiple hbla (by
      simpa only [Nat.mul_comm l (l * a)] using productBound hla le_rfl)
    apply avoidR
    refine ⟨l * (l * a) :: List.replicate l a, _, by simp,
      ?_, ?_, hrtop⟩
    · simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      ring
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hrlla
      · rwa [List.eq_of_mem_replicate hx]
  have hrL : R l := by
    simpa using blueMultiple (blueSmall (a := 1) (by decide) (by decide)) (by simpa using hlN)
  have hex : ∃ m, R m := ⟨l, hrL⟩
  let m := Nat.find hex
  have hrm : R m := Nat.find_spec hex
  have hml : m ≤ l := Nat.find_min' hex hrL
  have hm : 4 ≤ m := by
    by_contra hm
    exact disjoint hrm (blueSmall hrm.1 (by omega))
  have blueBelow {a : ℕ} (ha : 0 < a) (ham : a < m) : B a :=
    (colourCases ha (ham.le.trans hrm.2.1)).resolve_left (Nat.find_min hex ham)
  have tailBound {D : ℕ} (hD : D ≤ 3 * (l + 1)) : D * (l - 1) ≤ N :=
    productBound hD (by omega)
  by_cases h4 : m = 4
  · have hr4 : R 4 := h4 ▸ hrm
    have hrOut : R (6 * (l - 1)) :=
      forcePair (blueSmall (a := 2) (by decide) (by decide))
        (blueSmall (a := 3) (by decide) (by decide)) (by decide) (by decide) (tailBound (by omega))
    have hb6 : B 6 := by
      apply (colourCases (by decide) (by simpa using productBound (a := 6) (b := 1) (by omega) (by omega))).resolve_left
      intro hr6
      refine avoidR ⟨List.replicate 6 4 ++ List.replicate (l - 5) 6, _,
        by simp; omega, ?_, ?_, hrOut⟩
      · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
        omega
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rwa [List.eq_of_mem_replicate hx]
        · rwa [List.eq_of_mem_replicate hx]
    have hrTail : R (2 * (l - 3)) := by
      apply (colourCases (by omega) (productBound (by omega) (by omega))).resolve_right
      intro ht
      apply avoidB (blueBlocks hb6 ht (blueSmall (a := 1) (by decide) (by decide))
        (p := 3) (q := l - 3) (by omega) ?_)
      rw [copies_div_mul (by omega) (by decide)]
      norm_num
    refine avoidR ⟨2 * (l - 3) :: List.replicate l 4, _, by simp, ?_, ?_, hrOut⟩
    · simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hrTail
      · rwa [List.eq_of_mem_replicate hx]
  by_cases h5 : m = 5
  · have hr5 : R 5 := h5 ▸ hrm
    have hb2 := blueSmall (a := 2) (by decide) (by decide)
    have hb3 := blueSmall (a := 3) (by decide) (by decide)
    have hb4 := blueBelow (a := 4) (by decide) (by omega)
    have hrA : R (2 * (l - 1)) :=
      forcePair (blueSmall (a := 1) (by decide) (by decide)) hb2
        (by decide) (by decide) (tailBound (by omega))
    have hrB : R (2 * l) := by
      simpa only [Nat.mul_comm] using blueMultiple hb2 (by
        simpa only [Nat.mul_comm l 2] using productBound (a := 2) (by omega) le_rfl)
    have hrC : R (3 * l) := by
      simpa only [Nat.mul_comm] using blueMultiple hb3 (by
        simpa only [Nat.mul_comm l 3] using productBound (a := 3) (by omega) le_rfl)
    have hrOut : R (12 * (l - 1)) :=
      forcePair hb3 hb4 (by decide) (by decide) (tailBound (by omega))
    refine avoidR ⟨2 * (l - 1) :: 2 * l :: 3 * l :: List.replicate (l - 2) 5, _,
      by simp; omega, ?_, ?_, hrOut⟩
    · simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact hrA
      · exact hrB
      · exact hrC
      · rwa [List.eq_of_mem_replicate hx]
  obtain ⟨D, u, v, hD, hu, hv, hsum, hDmax⟩ := consecutiveGaps (m := m) (by omega)
  have forceGap {d : ℕ} (hd : Gap m d) (hdD : d ≤ D) : R (d * (l - 1)) := by
    obtain ⟨a, b, ha, hab, hbm, he⟩ := hd
    exact forcePair (blueBelow ha (hab.trans hbm)) (blueBelow (ha.trans hab) hbm) hab he
      (tailBound (by omega))
  refine avoidR ⟨u * (l - 1) :: v * (l - 1) :: List.replicate (l - 1) m, _,
    by simp; omega, ?_, ?_, forceGap hD le_rfl⟩
  · simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    rw [hsum]
    ring
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact forceGap hu (by omega)
    · exact forceGap hv (by omega)
    · rwa [List.eq_of_mem_replicate hx]

private theorem reciprocalSumLower {w : List ℕ} {N : ℕ}
    (hw : ∀ x ∈ w, 0 < x ∧ x ≤ N) :
    (w.length : ℚ) / N ≤ (w.map fun x : ℕ => (1 : ℚ) / x).sum := by
  have h := List.sum_le_sum (l := w) (f := fun _ => (1 : ℚ) / N)
    (g := fun x : ℕ => (1 : ℚ) / x) fun x hx =>
      one_div_le_one_div_of_le (by exact_mod_cast (hw x hx).1)
        (by exact_mod_cast (hw x hx).2)
  simpa [List.map_const', nsmul_eq_mul, div_eq_mul_inv] using h

private theorem reciprocalSumUpper {w : List ℕ} {A : ℕ} (hA : 0 < A)
    (hw : ∀ x ∈ w, A ≤ x) :
    (w.map fun x : ℕ => (1 : ℚ) / x).sum ≤ (w.length : ℚ) / A := by
  have h := List.sum_le_sum (l := w) (f := fun x : ℕ => (1 : ℚ) / x)
    (g := fun _ => (1 : ℚ) / A) fun x hx =>
      one_div_le_one_div_of_le (by exact_mod_cast hA) (by exact_mod_cast hw x hx)
  simpa [List.map_const', nsmul_eq_mul, div_eq_mul_inv] using h

private theorem inputsAboveOutput {w : List ℕ} {N v : ℕ} (hN : 0 < N)
    (hlen : 2 ≤ w.length) (hw : ∀ x ∈ w, 0 < x ∧ x ≤ N)
    (hsum : (w.map fun x : ℕ => (1 : ℚ) / x).sum = 1 / v) {x : ℕ} (hx : x ∈ w) :
    v < x := by
  by_contra! h
  have hxpos := (hw x hx).1
  have hrec : (1 : ℚ) / v ≤ 1 / x :=
    one_div_le_one_div_of_le (by exact_mod_cast hxpos) (by exact_mod_cast h)
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  have hrest : 0 < (a ++ b).length := by simp only [List.length_append, List.length_cons] at *; omega
  have hsumRest := reciprocalSumLower (w := a ++ b) (N := N) (fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact hw y (List.mem_append_left _ hy)
    · exact hw y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
  have hpos : (0 : ℚ) < ((a ++ b).length : ℚ) / N := by positivity
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum hsumRest
  linarith

private def consecutiveColour (k x : ℕ) : Bool := decide (3 ≤ x ∧ x < 3 * k)

private theorem avoidingColourConsecutive {l n : ℕ} (hl : 5 ≤ l) (hn : n < 3 * l * (l + 1)) :
    ∃ colour : ℕ → Bool, ¬ HasRed (l + 1) n colour ∧ ¬ HasBlueConsecutive l n colour := by
  let k := l + 1
  refine ⟨consecutiveColour k, ?_, ?_⟩
  · rintro ⟨w, v, hlen, hsum, hw, hv⟩
    have hmin := List.length_nsmul_le_sum w 3
      (fun x hx => (of_decide_eq_true (hw x hx).2.2 : 3 ≤ x ∧ x < 3 * k).1)
    have hmin' : 3 * k ≤ v := by simpa [hlen, hsum, nsmul_eq_mul, Nat.mul_comm] using hmin
    exact (of_decide_eq_true hv.2.2 : 3 ≤ v ∧ v < 3 * k).2.not_ge hmin'
  · rintro ⟨w, v, hlen, hsum, hw, hv⟩
    have hvn := hv.2.1
    have hpositive {x : ℕ} (hx : x ∈ w) : 0 < x ∧ x ≤ n :=
      ⟨(hw x hx).1, (hw x hx).2.1⟩
    have range {x : ℕ} (hx : InColour n (consecutiveColour k) false x) :
        x = 1 ∨ x = 2 ∨ 3 * k ≤ x := by
      have h := of_decide_eq_false hx.2.2
      change ¬ (3 ≤ x ∧ x < 3 * k) at h
      have := hx.1
      omega
    have hkn : 0 < 3 * k := by dsimp [k]; omega
    have hkq : (0 : ℚ) < (3 * k : ℕ) := by exact_mod_cast hkn
    have hhalf : (l : ℚ) / (3 * k : ℕ) < 1 / 2 := by
      apply (div_lt_div_iff₀ hkq (by norm_num)).2
      dsimp [k]
      push_cast
      linarith
    have hgreater {x : ℕ} (hx : x ∈ w) : v < x :=
      inputsAboveOutput (hv.1.trans_le hvn) (by omega) (fun _ => hpositive) hsum hx
    rcases range hv with rfl | rfl | hvLarge
    · by_cases htwo : 2 ∈ w
      · obtain ⟨a, b, rfl⟩ := List.append_of_mem htwo
        have hrestLength : (a ++ b).length = l - 1 := by
          simp only [List.length_append, List.length_cons] at *
          omega
        have hin {x : ℕ} (hx : x ∈ a ++ b) : x ∈ a ++ 2 :: b := by
          simpa only [List.mem_append, List.mem_cons] using
            (List.mem_append.mp hx).imp_right (fun h => Or.inr h)
        have hrestSum : ((a ++ b).map fun x : ℕ => (1 : ℚ) / x).sum = 1 / (2 : ℕ) := by
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            Nat.cast_one, Nat.cast_ofNat] at hsum ⊢
          linarith
        have hrestUpper := reciprocalSumUpper hkn (w := a ++ b) fun x hx => by
          have hx2 := inputsAboveOutput (hv.1.trans_le hvn) (by omega) (fun _ hy => hpositive (hin hy)) hrestSum hx
          rcases range (hw x (hin hx)) with h | h | h <;> omega
        rw [hrestSum, hrestLength] at hrestUpper
        have hle : ((l - 1 : ℕ) : ℚ) / (3 * k : ℕ) ≤ (l : ℚ) / (3 * k : ℕ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le l 1) hkq.le
        exact hhalf.not_ge (hrestUpper.trans hle)
      · have hupper := reciprocalSumUpper hkn (w := w) fun x hx => by
          have hx1 := hgreater hx
          rcases range (hw x hx) with rfl | rfl | h
          · omega
          · exact (htwo hx).elim
          · exact h
        rw [hlen, hsum] at hupper
        exact hhalf.not_ge ((by norm_num : (1 / 2 : ℚ) ≤ 1 / (1 : ℕ)).trans hupper)
    · have hupper := reciprocalSumUpper hkn (w := w) fun x hx => by
        have hx2 := hgreater hx
        rcases range (hw x hx) with h | h | h <;> omega
      rw [hlen, hsum] at hupper
      exact hhalf.not_ge (by simpa using hupper)
    · have hlower := reciprocalSumLower (w := w) (N := n) (fun _ => hpositive)
      rw [hlen, hsum] at hlower
      have hvbound : (1 : ℚ) / v ≤ 1 / (3 * k : ℕ) :=
        one_div_le_one_div_of_le hkq (by exact_mod_cast hvLarge)
      have hnq : (0 : ℚ) < n := by exact_mod_cast hv.1.trans_le hvn
      have hstrict : (1 : ℚ) / (3 * k : ℕ) < (l : ℚ) / n := by
        apply (div_lt_div_iff₀ hkq hnq).2
        rw [one_mul]
        exact_mod_cast (show n < l * (3 * k) by
          simpa [k, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hn)
      exact hstrict.not_ge (hlower.trans hvbound)

/-- For every `l ≥ 5`, the least forcing endpoint with `l + 1` additive summands and
`l` reciprocal summands is `3 * l * (l + 1)`. -/
public theorem exactEndpointConsecutive {l : ℕ} (hl : 5 ≤ l) :
    let forces (n : ℕ) : Prop :=
      ∀ colour : ℕ → Bool, HasRed (l + 1) n colour ∨
        ∃ (u : List ℕ) (v : ℕ), u.length = l ∧
          (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
          (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v
    forces (3 * l * (l + 1)) ∧ ∀ n < 3 * l * (l + 1), ¬ forces n := by
  refine ⟨?_, ?_⟩
  · rw [show 3 * l * (l + 1) = 3 * (l + 1) * l by ac_rfl]
    exact upperConsecutive hl
  · intro n hn hf
    obtain ⟨colour, hred, hblue⟩ := avoidingColourConsecutive hl hn
    exact (hf colour).elim hred hblue

end GaiserZavhorodko
