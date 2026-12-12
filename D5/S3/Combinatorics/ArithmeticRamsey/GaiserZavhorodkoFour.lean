/- GID: D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least forcing endpoint for k additive and four reciprocal summands is 16k for every k at least 5. -/

module

public import D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoThree
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four-reciprocal-summand branch of Gaiser–Zavhorodko Open Problem 5.2

Table 1 of arXiv:2612.02949v1 gives the endpoint at `k = 5`, and Theorem 3.3
gives the formula for sufficiently large `k`. The lower bound uses the
interval colouring of Lemma 3.1 and Theorem 3.3, with a uniform rational gap
for four inputs. The upper bound uses repeated-entry colour constraints
and explicit additive multiplicities for every `k ≥ 5`.
-/

namespace GaiserZavhorodko

private def HasBlueFour (n : ℕ) (colour : ℕ → Bool) : Prop :=
  ∃ (u : List ℕ) (v : ℕ), u.length = 4 ∧
    (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
    (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v

private def ForcesFour (k n : ℕ) : Prop :=
  ∀ colour : ℕ → Bool, HasRed k n colour ∨ HasBlueFour n colour

private theorem redScaled {k n a v : ℕ} {colour : ℕ → Bool}
    (avoid : ¬ HasRed k n colour) (u : List ℕ)
    (hlen : u.length = k) (hsum : u.sum = v)
    (hu : ∀ x ∈ u, InColour n colour true (x * a))
    (hv : InColour n colour true (v * a)) : False := by
  have sumScaled (w : List ℕ) : (w.map (· * a)).sum = w.sum * a := by
    induction w with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul]
  refine avoid ⟨u.map (· * a), v * a, by simpa using hlen, ?_, ?_, hv⟩
  · rw [sumScaled, hsum]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hu y hy

private theorem blueQuadruple {n a b c d v : ℕ} {colour : ℕ → Bool}
    (avoid : ¬ HasBlueFour n colour)
    (ha : InColour n colour false a) (hb : InColour n colour false b)
    (hc : InColour n colour false c) (hd : InColour n colour false d)
    (hv : InColour n colour false v)
    (hsum : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d = 1 / v) : False := by
  refine avoid ⟨[a, b, c, d], v, rfl, ?_, ?_, hv⟩
  · simpa [List.sum_cons, add_assoc] using hsum
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd

private theorem upperFour {k : ℕ} (hk : 5 ≤ k) : ForcesFour k (16 * k) := by
  intro colour
  by_contra h
  have avoidR : ¬ HasRed k (16 * k) colour := fun hr => h (Or.inl hr)
  have avoidB : ¬ HasBlueFour (16 * k) colour := fun hb => h (Or.inr hb)
  let R := InColour (16 * k) colour true
  let B := InColour (16 * k) colour false
  have chooseColour (x : ℕ) (hp : 0 < x) (hn : x ≤ 16 * k) : R x ∨ B x := by
    cases hx : colour x
    · exact Or.inr ⟨hp, hn, hx⟩
    · exact Or.inl ⟨hp, hn, hx⟩
  have disjoint {x : ℕ} (hr : R x) (hb : B x) : False :=
    Bool.noConfusion (hr.2.2.symm.trans hb.2.2)
  have redMultiple {x : ℕ} (hx : R x) (hn : k * x ≤ 16 * k) : B (k * x) := by
    apply (chooseColour _ (Nat.mul_pos (by omega) hx.1) hn).resolve_left
    intro ht
    exact redScaled avoidR (List.replicate k 1) (by simp) (by simp)
      (fun y hy => by simpa [List.eq_of_mem_replicate hy] using hx) ht
  have blueMultiple {x : ℕ} (hx : B x) (hn : 4 * x ≤ 16 * k) : R (4 * x) := by
    apply (chooseColour _ (Nat.mul_pos (by decide) hx.1) hn).resolve_right
    intro ht
    apply blueQuadruple avoidB ht ht ht ht hx
    have hxq : (0 : ℚ) < x := by exact_mod_cast hx.1
    push_cast
    field_simp
    norm_num

  -- Both colours of 1 produce the same four-colour configuration at a different scale.
  obtain ⟨a, ha, hr1, hb4, hr16, hrOut, hk8⟩ :
      ∃ a : ℕ, (a = 1 ∨ a = 4) ∧ R a ∧ B (4 * a) ∧ R (16 * a) ∧
        R ((4 * k) * a) ∧ (k = 8 → ¬ B (2 * a)) := by
    rcases chooseColour 1 (by omega) (by omega) with hr | hb
    · have hbk : B k := by simpa using redMultiple hr (by simp; omega)
      have hr4k : R (4 * k) := blueMultiple hbk (by omega)
      have hb4 : B 4 := (chooseColour 4 (by omega) (by omega)).resolve_left fun hr4 => by
        have hbk4 := redMultiple hr4 (by rw [Nat.mul_comm]; omega)
        exact disjoint hr4k (by simpa [Nat.mul_comm] using hbk4)
      have hr16 : R 16 := blueMultiple hb4 (by omega)
      refine ⟨1, Or.inl rfl, hr, by simpa, by simpa, by simpa, ?_⟩
      intro h8 hb2
      have hr8 := blueMultiple hb2 (by omega)
      have hb8 : B 8 := by simpa only [h8] using hbk
      exact disjoint hr8 hb8
    · have hr4 : R 4 := blueMultiple hb (by omega)
      have hb4k : B (4 * k) := by
        simpa [Nat.mul_comm] using redMultiple hr4 (by rw [Nat.mul_comm]; omega)
      have hr16k : R (16 * k) := by
        simpa [← Nat.mul_assoc] using blueMultiple hb4k (by omega)
      have hb16 : B 16 := (chooseColour 16 (by omega) (by omega)).resolve_left fun hr16 => by
        have hbk16 := redMultiple hr16 (by rw [Nat.mul_comm])
        exact disjoint hr16k (by simpa [Nat.mul_comm] using hbk16)
      have hr64 : R 64 := blueMultiple hb16 (by omega)
      have hrk : R k := (chooseColour k (by omega) (by omega)).resolve_right fun hbk =>
        disjoint (blueMultiple hbk (by omega)) hb4k
      refine ⟨4, Or.inr rfl, hr4, hb16, hr64, ?_, ?_⟩
      · simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hr16k
      · intro h8 hb8
        have hr8 : R 8 := by simpa only [h8] using hrk
        exact disjoint hr8 hb8
  have haPos : 0 < a := by rcases ha with rfl | rfl <;> decide
  have haLe : a ≤ 4 := by omega
  have forceEight (hb2 : B (2 * a)) : R (8 * a) := by
    simpa [← Nat.mul_assoc] using blueMultiple hb2 (by omega)
  rcases chooseColour (2 * a) (by omega) (by omega) with hr2 | hb2
  · by_cases h8 : k = 8
    · exact redScaled avoidR (List.replicate 8 2) (by simpa using h8.symm) rfl
        (fun x hx => by simpa [List.eq_of_mem_replicate hx] using hr2) hr16
    by_cases h9 : k = 9
    · apply redScaled avoidR (List.replicate 2 1 ++ List.replicate 7 2)
        (by simpa using h9.symm) rfl _ hr16
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simpa [List.eq_of_mem_replicate hx] using hr1
      · simpa [List.eq_of_mem_replicate hx] using hr2
    let q := k / 5
    let r := k % 5
    have slots : q + 3 * r ≤ k := by dsimp [q, r]; omega
    apply redScaled avoidR
      (List.replicate (k - q - 3 * r) 1 ++ List.replicate (3 * r) 2 ++ List.replicate q 16)
      _ _ _ hrOut
    · simp only [List.length_append, List.length_replicate]
      omega
    · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul]
      dsimp [q, r] at *
      omega
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · simpa [List.eq_of_mem_replicate hx] using hr1
      · simpa [List.eq_of_mem_replicate hx] using hr2
      · simpa [List.eq_of_mem_replicate hx] using hr16
  · by_cases h8 : k = 8
    · exact hk8 h8 hb2
    have hr8 := forceEight hb2
    by_cases h9 : k = 9
    · apply redScaled avoidR (8 :: List.replicate 8 1) (by simpa using h9.symm) rfl _ hr16
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr8
      · simpa [List.eq_of_mem_replicate hx] using hr1
    have hr12 : R (12 * a) := by
      apply (chooseColour _ (by omega) (by omega)).resolve_right
      intro hb12
      apply blueQuadruple avoidB hb4 hb12 hb12 hb12 hb2
      have haq : (0 : ℚ) < a := by exact_mod_cast haPos
      push_cast
      field_simp
      norm_num
    let q := k / 5
    let r := k % 5
    have hrq : r ≤ 2 * q := by dsimp [q, r]; omega
    let m := q + r
    let p := (2 * q - r) / 2
    let e := (2 * q - r) % 2
    have hm : m ≤ k := by dsimp [m, q, r]; omega
    have hp : p + e ≤ m := by dsimp [p, e, m]; omega
    apply redScaled avoidR
      (List.replicate (k - m) 1 ++ List.replicate (m - p - e) 8 ++
        List.replicate e 12 ++ List.replicate p 16)
      _ _ _ hrOut
    · simp only [List.length_append, List.length_replicate]
      omega
    · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul]
      dsimp [m, p, e, q, r] at *
      omega
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · simpa [List.eq_of_mem_replicate hx] using hr1
      · simpa [List.eq_of_mem_replicate hx] using hr8
      · simpa [List.eq_of_mem_replicate hx] using hr12
      · simpa [List.eq_of_mem_replicate hx] using hr16

private def fourIntervalColour (k x : ℕ) : Bool := decide (4 ≤ x ∧ x < 4 * k)

private theorem blueRangeFour {k n x : ℕ}
    (hx : InColour n (fourIntervalColour k) false x) : x ≤ 3 ∨ 4 * k ≤ x := by
  have h := of_decide_eq_false hx.2.2
  change ¬ (4 ≤ x ∧ x < 4 * k) at h
  omega

private def scaledFour (x : ℕ) : ℚ := 6 * (1 / (x : ℚ))

private theorem scaledFour_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    scaledFour y ≤ scaledFour x := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hxyq : (x : ℚ) ≤ y := by exact_mod_cast hxy
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hxq hxyq) (by norm_num)

private theorem scaledFour_lt {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    scaledFour y < scaledFour x := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hxyq : (x : ℚ) < y := by exact_mod_cast hxy
  exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hxq hxyq) (by norm_num)

private def smallPartFour (x : ℕ) : ℤ :=
  if x = 1 then 6 else if x = 2 then 3 else if x = 3 then 2 else 0

private def remainderFour (x : ℕ) : ℚ := if x ≤ 3 then 0 else scaledFour x

private theorem scaledFour_split {x : ℕ} (hx : 0 < x) :
    scaledFour x = (smallPartFour x : ℚ) + remainderFour x := by
  by_cases hs : x ≤ 3
  · have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num [smallPartFour, remainderFour, scaledFour]
  · simp [smallPartFour, remainderFour, hs,
      show x ≠ 1 by omega, show x ≠ 2 by omega, show x ≠ 3 by omega]

private theorem scaledFour_large {k x : ℕ} (hk : 5 ≤ k) (hx : 4 * k ≤ x) :
    scaledFour x ≤ 3 / 10 := by
  calc
    scaledFour x ≤ scaledFour 20 := scaledFour_le (by decide) (by omega)
    _ = 3 / 10 := by norm_num [scaledFour]

private theorem remainderFour_bounds {k n x : ℕ} (hk : 5 ≤ k)
    (hx : InColour n (fourIntervalColour k) false x) :
    0 ≤ remainderFour x ∧ remainderFour x ≤ 3 / 10 := by
  rcases blueRangeFour hx with hs | hl
  · norm_num [remainderFour, hs]
  · have hxq : (0 : ℚ) < x := by exact_mod_cast hx.1
    rw [remainderFour, ite_eq_right (by omega)]
    exact ⟨by unfold scaledFour; positivity, scaledFour_large hk hl⟩

private theorem remainderFour_pos {x : ℕ} (hx : 3 < x) : 0 < remainderFour x := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [remainderFour, ite_eq_right (by omega)]
  unfold scaledFour
  positivity

private theorem noBlueFour {k n a b c d v : ℕ} (hk : 5 ≤ k) (hn : n < 16 * k)
    (ha : InColour n (fourIntervalColour k) false a)
    (hb : InColour n (fourIntervalColour k) false b)
    (hc : InColour n (fourIntervalColour k) false c)
    (hd : InColour n (fourIntervalColour k) false d)
    (hv : InColour n (fourIntervalColour k) false v)
    (heq : scaledFour a + scaledFour b + scaledFour c + scaledFour d = scaledFour v) :
    False := by
  rcases blueRangeFour hv with hvs | hvl
  · by_cases allSmall : a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3 ∧ d ≤ 3
    · have ht : scaledFour 3 = 2 := by norm_num [scaledFour]
      have ho : scaledFour 1 = 6 := by norm_num [scaledFour]
      linarith [scaledFour_le (x := 1) (by decide) hv.1, scaledFour_le ha.1 allSmall.1,
        scaledFour_le hb.1 allSmall.2.1, scaledFour_le hc.1 allSmall.2.2.1,
        scaledFour_le hd.1 allSmall.2.2.2]
    by_cases allLarge : 3 < a ∧ 3 < b ∧ 3 < c ∧ 3 < d
    · have large {x : ℕ} (hx : InColour n (fourIntervalColour k) false x) (h : 3 < x) :
          scaledFour x ≤ 3 / 10 :=
        scaledFour_large hk ((blueRangeFour hx).resolve_left (by omega))
      have ht : scaledFour 3 = 2 := by norm_num [scaledFour]
      linarith [scaledFour_le hv.1 hvs, large ha allLarge.1, large hb allLarge.2.1,
        large hc allLarge.2.2.1, large hd allLarge.2.2.2]
    -- A large input contributes a positive remainder. A small input contributes zero.
    have ba := remainderFour_bounds hk ha
    have bb := remainderFour_bounds hk hb
    have bc := remainderFour_bounds hk hc
    have bd := remainderFour_bounds hk hd
    let rem := remainderFour a + remainderFour b + remainderFour c + remainderFour d
    have hpos : 0 < rem := by
      have hl : 3 < a ∨ 3 < b ∨ 3 < c ∨ 3 < d := by omega
      rcases hl with hl | hl | hl | hl <;>
        dsimp [rem] <;> linarith [remainderFour_pos hl, ba.1, bb.1, bc.1, bd.1]
    have hlt : rem < 1 := by
      have hs : a ≤ 3 ∨ b ≤ 3 ∨ c ≤ 3 ∨ d ≤ 3 := by omega
      rcases hs with hs | hs | hs | hs <;>
        dsimp [rem] <;> simp only [remainderFour, ite_eq_left hs] at * <;>
        linarith [ba.2, bb.2, bc.2, bd.2]
    let delta := smallPartFour v - smallPartFour a - smallPartFour b -
      smallPartFour c - smallPartFour d
    have hdelta : (delta : ℚ) = rem := by
      have hv0 : remainderFour v = 0 := ite_eq_left hvs
      rw [scaledFour_split ha.1, scaledFour_split hb.1, scaledFour_split hc.1,
        scaledFour_split hd.1, scaledFour_split hv.1, hv0] at heq
      dsimp [delta, rem]
      push_cast
      linarith
    have dlo : 0 < delta := by exact_mod_cast (hdelta ▸ hpos : (0 : ℚ) < delta)
    have dhi : delta < 1 := by exact_mod_cast (hdelta ▸ hlt : (delta : ℚ) < 1)
    omega
  · have below {x : ℕ} (hx : InColour n (fourIntervalColour k) false x) :
        scaledFour (16 * k) < scaledFour x :=
      scaledFour_lt hx.1 (hx.2.1.trans_lt hn)
    have hscale : 4 * scaledFour (16 * k) = scaledFour (4 * k) := by
      have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
      unfold scaledFour
      push_cast
      field_simp
      norm_num
    linarith [below ha, below hb, below hc, below hd, scaledFour_le (by omega) hvl]

private theorem lowerFour {k n : ℕ} (hk : 5 ≤ k) (hn : n < 16 * k) :
    ¬ ForcesFour k n := by
  intro forces
  rcases forces (fourIntervalColour k) with ⟨u, v, hlen, hsum, hu, hv⟩ |
    ⟨u, v, hlen, hsum, hu, hv⟩
  · have hmin := List.length_nsmul_le_sum u 4
        (fun x hx => (of_decide_eq_true (hu x hx).2.2 : 4 ≤ x ∧ x < 4 * k).1)
    have hvlt := (of_decide_eq_true hv.2.2 : 4 ≤ v ∧ v < 4 * k).2
    have hmin' : 4 * k ≤ v := by simpa [hlen, hsum, nsmul_eq_mul, Nat.mul_comm] using hmin
    omega
  · obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
    apply noBlueFour hk hn (hu a (by simp)) (hu b (by simp)) (hu c (by simp))
      (hu d (by simp)) hv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    unfold scaledFour
    rw [← hsum]
    ring

/-- The least forcing endpoint with four reciprocal summands is `16 * k` for every `k ≥ 5`. -/
public theorem exactEndpointFour {k : ℕ} (hk : 5 ≤ k) :
    let forces (n : ℕ) : Prop :=
      ∀ colour : ℕ → Bool, HasRed k n colour ∨
        ∃ (u : List ℕ) (v : ℕ), u.length = 4 ∧
          (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
          (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v
    forces (16 * k) ∧ ∀ n < 16 * k, ¬ forces n :=
  ⟨upperFour hk, fun _ hn => lowerFour hk hn⟩

end GaiserZavhorodko
