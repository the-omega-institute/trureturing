/- GID: D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoThree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoThree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least forcing endpoint for k additive and three reciprocal summands is 9k. -/

module

public import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The three-reciprocal-summand branch of Gaiser–Zavhorodko Problem 5.2

See Table 1, Lemma 3.1, Theorem 3.3 and Open Problem 5.2 of arXiv:2612.02949v1.
The uniform proof specializes the lower-bound interval and the large-`k` blue-1
forcing argument from the paper and uses explicit forcing for the other cases.
-/

namespace GaiserZavhorodko

/-- Membership in the positive interval with the given color. -/
@[expose] public def InColour (n : ℕ) (colour : ℕ → Bool) (b : Bool) (x : ℕ) : Prop :=
  0 < x ∧ x ≤ n ∧ colour x = b

/-- An additive solution with `k` red inputs and a red output. -/
@[expose] public def HasRed (k n : ℕ) (colour : ℕ → Bool) : Prop :=
  ∃ (u : List ℕ) (v : ℕ), u.length = k ∧ u.sum = v ∧
    (∀ x ∈ u, InColour n colour true x) ∧ InColour n colour true v

/-- A reciprocal solution with three blue inputs and a blue output. -/
@[expose] public def HasBlueThree (n : ℕ) (colour : ℕ → Bool) : Prop :=
  ∃ (u : List ℕ) (v : ℕ), u.length = 3 ∧
    (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
    (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v

/-- Every two-coloring of the interval has a prescribed monochromatic solution. -/
@[expose] public def ForcesThree (k n : ℕ) : Prop :=
  ∀ colour : ℕ → Bool, HasRed k n colour ∨ HasBlueThree n colour

private theorem redClause {k n : ℕ} {colour : ℕ → Bool} (avoid : ¬ HasRed k n colour)
    (u : List ℕ) (v : ℕ) (hlen : u.length = k) (hsum : u.sum = v)
    (bounds : ∀ x ∈ v :: u, 0 < x ∧ x ≤ n) :
    ¬ (∀ x ∈ v :: u, colour x = true) := by
  intro h
  have member x (hx : x ∈ v :: u) : InColour n colour true x :=
    ⟨(bounds x hx).1, (bounds x hx).2, h x hx⟩
  exact avoid ⟨u, v, hlen, hsum, fun x hx => member x (List.mem_cons_of_mem _ hx),
    member v (by simp)⟩

private theorem blueTriple {n a b c v : ℕ} {colour : ℕ → Bool}
    (avoid : ¬ HasBlueThree n colour)
    (ha : InColour n colour false a) (hb : InColour n colour false b)
    (hc : InColour n colour false c) (hv : InColour n colour false v)
    (hsum : (1 : ℚ) / a + 1 / b + 1 / c = 1 / v) : False := by
  refine avoid ⟨[a, b, c], v, rfl, ?_, ?_, hv⟩
  · simpa [List.sum_cons, ← add_assoc] using hsum
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc

private theorem red_replicate {k n a : ℕ} {colour : ℕ → Bool}
    (avoid : ¬ HasRed k n colour)
    (ha : InColour n colour true a) (ht : InColour n colour true (k * a)) : False := by
  exact avoid ⟨List.replicate k a, k * a, by simp, by simp, fun x hx => by
    simpa [List.eq_of_mem_replicate hx] using ha, ht⟩

private theorem red_blocks {k n a b c v m p q : ℕ} {colour : ℕ → Bool}
    (avoid : ¬ HasRed k n colour)
    (ha : InColour n colour true a) (hb : InColour n colour true b)
    (hc : InColour n colour true c) (hv : InColour n colour true v)
    (hlen : m + p + q = k) (hsum : m * a + p * b + q * c = v) : False := by
  refine avoid ⟨(List.replicate m a ++ List.replicate p b) ++ List.replicate q c, v,
    by simpa [add_assoc] using hlen, by simpa [add_assoc] using hsum, ?_, hv⟩
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · simpa [List.eq_of_mem_replicate hx] using ha
  · simpa [List.eq_of_mem_replicate hx] using hb
  · simpa [List.eq_of_mem_replicate hx] using hc

private theorem blue_scale {n a : ℕ} {colour : ℕ → Bool}
    (avoid : ¬ HasBlueThree n colour)
    (ha : InColour n colour false a) (ht : InColour n colour false (3 * a)) : False := by
  apply blueTriple avoid ht ht ht ha
  have hpos : (0 : ℚ) < a := by exact_mod_cast ha.1
  push_cast
  field_simp
  norm_num

private theorem five_eight {k : ℕ} (hk : 4 ≤ k)
    (h6 : k ≠ 6) (h7 : k ≠ 7) (h9 : k ≠ 9) (h11 : k ≠ 11) :
    ∃ a b : ℕ, 5 * a + 8 * b = 2 * k := by
  by_cases large : 16 ≤ k
  · let b := (4 * k) % 5
    let a := (2 * k - 8 * b) / 5
    refine ⟨a, b, ?_⟩
    dsimp [a, b]
    omega
  · interval_cases k <;> try contradiction
    · exact ⟨0, 1, rfl⟩
    · exact ⟨2, 0, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨4, 0, rfl⟩
    · exact ⟨0, 3, rfl⟩
    · exact ⟨2, 2, rfl⟩
    · exact ⟨4, 1, rfl⟩
    · exact ⟨6, 0, rfl⟩

private theorem upper {k : ℕ} (hk : 4 ≤ k) : ForcesThree k (9 * k) := by
  intro colour
  by_contra h
  have avoidR : ¬ HasRed k (9 * k) colour := fun hr => h (Or.inl hr)
  have avoidB : ¬ HasBlueThree (9 * k) colour := fun hb => h (Or.inr hb)
  let R := InColour (9 * k) colour true
  let B := InColour (9 * k) colour false
  have chooseColour (x : ℕ) (hp : 0 < x) (hb : x ≤ 9 * k) : R x ∨ B x := by
    cases hx : colour x
    · exact Or.inr ⟨hp, hb, hx⟩
    · exact Or.inl ⟨hp, hb, hx⟩
  have redOfNotBlue {x : ℕ} (hp : 0 < x) (hb : x ≤ 9 * k) (hx : ¬ B x) : R x :=
    (chooseColour x hp hb).resolve_right hx
  have blueOfNotRed {x : ℕ} (hp : 0 < x) (hb : x ≤ 9 * k) (hx : ¬ R x) : B x :=
    (chooseColour x hp hb).resolve_left hx
  have disjoint {x : ℕ} (hr : R x) (hb : B x) : False := by
    exact Bool.noConfusion (hr.2.2.symm.trans hb.2.2)
  have redMultiple {x : ℕ} (hx : R x) (hn : k * x ≤ 9 * k) : B (k * x) :=
    blueOfNotRed (Nat.mul_pos (by omega) hx.1) hn (red_replicate avoidR hx)
  have blueMultiple {x : ℕ} (hx : B x) (hn : 3 * x ≤ 9 * k) : R (3 * x) :=
    redOfNotBlue (by have := hx.1; omega) hn (blue_scale avoidB hx)
  rcases chooseColour 1 (by omega) (by omega) with hr1 | hb1
  · have hbk : B k := by simpa using redMultiple hr1 (by simp; omega)
    have hr3k : R (3 * k) := blueMultiple hbk (by omega)
    have hb3 : B 3 := blueOfNotRed (by omega) (by omega) fun hr3 =>
      disjoint hr3k (by simpa [Nat.mul_comm] using redMultiple hr3 (by omega))
    have hr9 : R 9 := blueMultiple hb3 (by omega)
    -- Replacing a 1 by a 9 adds 8, and replacing a 1 by a 2 adds 1.
    have hb2 : B 2 := blueOfNotRed (by omega) (by omega) fun hr2 => by
      let q := k / 4
      let r := k % 4
      exact red_blocks avoidR hr1 hr2 hr9 hr3k
        (m := k - q - 2 * r) (p := 2 * r) (q := q)
        (by dsimp [q, r]; omega) (by dsimp [q, r]; omega)
    have hr6 : R 6 := blueMultiple hb2 (by omega)
    by_cases h6 : k = 6
    · exact disjoint hr6 (h6 ▸ hbk)
    by_cases h9 : k = 9
    · exact disjoint hr9 (h9 ▸ hbk)
    have forceEight (hb4 : B 4) : R 8 := by
      apply redOfNotBlue (by omega) (by omega)
      intro hb8
      exact blueTriple avoidB hb4 hb8 hb8 hb2 (by norm_num)
    by_cases h7 : k = 7
    · subst k
      have hb4 : B 4 := blueOfNotRed (by decide) (by decide) fun hr4 =>
        red_blocks avoidR hr1 hr4 hr9 hr3k (m := 4) (p := 2) (q := 1) rfl rfl
      exact red_blocks avoidR hr1 (forceEight hb4) hr9 hr3k (m := 5) (p := 2) (q := 0) rfl rfl
    by_cases h11 : k = 11
    · subst k
      have hb4 : B 4 := blueOfNotRed (by decide) (by decide) fun hr4 =>
        red_blocks avoidR hr1 hr4 hr9 hr3k (m := 7) (p := 2) (q := 2) rfl rfl
      exact red_blocks avoidR hr1 (forceEight hb4) hr9 hr3k (m := 8) (p := 2) (q := 1) rfl rfl
    obtain ⟨a, b, hab⟩ := five_eight hk h6 h7 h9 h11
    exact red_blocks avoidR hr1 hr6 hr9 hr3k (m := k - a - b) (p := a) (q := b)
      (by omega) (by omega)
  · have hr3 : R 3 := blueMultiple hb1 (by omega)
    have hb3k : B (3 * k) := by simpa [Nat.mul_comm] using redMultiple hr3 (by omega)
    have hrk : R k := redOfNotBlue (by omega) (by omega)
      fun hbk => disjoint (blueMultiple hbk (by omega)) hb3k
    have hr9k : R (9 * k) := by
      have hr := blueMultiple hb3k (by omega)
      convert hr using 1
      omega
    have hb9 : B 9 := blueOfNotRed (by omega) (by omega) fun hr9 =>
      disjoint hr9k (by simpa [Nat.mul_comm] using redMultiple hr9 (by omega))
    have hr27 : R 27 := blueMultiple hb9 (by omega)
    by_cases large : 15 ≤ k
    · have hb5 : B 5 := blueOfNotRed (by omega) (by omega) fun hr5 =>
        red_blocks avoidR hr3 hrk hr5 hr9k (m := k - 15) (p := 6) (q := 9)
          (by omega) (by omega)
      have hb6 : B 6 := blueOfNotRed (by omega) (by omega) fun hr6 =>
        red_blocks avoidR hr3 hrk hr6 hr9k (m := k - 12) (p := 6) (q := 6)
          (by omega) (by omega)
      have hr15 : R 15 := blueMultiple hb5 (by omega)
      have hr18 : R 18 := blueMultiple hb6 (by omega)
      by_cases even : k % 2 = 0
      · exact red_blocks avoidR hr3 hr15 hr18 hr9k (m := k / 2) (p := k / 2) (q := 0)
          (by omega) (by omega)
      · exact red_blocks avoidR hr3 hr15 hr18 hr9k
          (m := (k + 1) / 2) (p := (k - 5) / 2) (q := 2) (by omega) (by omega)
    have forceTwo (hb4 : B 4) : R 2 := redOfNotBlue (by omega) (by omega) fun hb2 =>
      blueTriple avoidB hb2 hb4 hb4 hb1 (by norm_num)
    dsimp only [R, B] at *
    clear R B
    interval_cases k
    · exact red_blocks avoidR hr3 hrk hr27 hr9k (m := 3) (p := 0) (q := 1) rfl rfl
    · exact red_blocks avoidR hr3 hrk hr27 hr9k (m := 1) (p := 3) (q := 1) rfl rfl
    · exact red_blocks avoidR hr3 hrk hr27 hr9k (m := 1) (p := 4) (q := 1) rfl rfl
    · have c5 := redClause avoidR [27, 7, 7, 7, 7, 5, 3] 63
        (by decide) (by decide) (by decide)
      have hb5 : InColour 63 colour false 5 := blueOfNotRed (by decide) (by decide) fun hr5 => by
        simp [hr27.2.2, hrk.2.2, hr5.2.2, hr3.2.2, hr9k.2.2] at c5
      have hr15 : InColour 63 colour true 15 := blueMultiple hb5 (by decide)
      have c2 := redClause avoidR [27, 15, 7, 7, 2, 2, 3] 63
        (by decide) (by decide) (by decide)
      have hb2 : InColour 63 colour false 2 := blueOfNotRed (by decide) (by decide) fun hr2 => by
        simp [hr27.2.2, hr15.2.2, hrk.2.2, hr2.2.2, hr3.2.2, hr9k.2.2] at c2
      have hr4 : InColour 63 colour true 4 := redOfNotBlue (by decide) (by decide) fun hb4 =>
        blueTriple avoidB hb2 hb4 hb4 hb1 (by norm_num)
      apply redClause avoidR [27, 15, 7, 4, 4, 3, 3] 63
        (by decide) (by decide) (by decide)
      simp [hr27.2.2, hr15.2.2, hrk.2.2, hr4.2.2, hr3.2.2, hr9k.2.2]
    · exact red_blocks avoidR hr3 hrk hr27 hr9k (m := 6) (p := 0) (q := 2) rfl rfl
    · exact disjoint hrk hb9
    · have c4 := redClause avoidR [27, 27, 10, 4, 4, 4, 4, 4, 3, 3] 90
        (by decide) (by decide) (by decide)
      have hr2 := forceTwo (blueOfNotRed (by decide) (by decide) fun hr4 => by
        simp [hr27.2.2, hrk.2.2, hr4.2.2, hr3.2.2, hr9k.2.2] at c4)
      apply redClause avoidR [27, 27, 10, 10, 2, 2, 3, 3, 3, 3] 90
        (by decide) (by decide) (by decide)
      simp [hr27.2.2, hrk.2.2, hr2.2.2, hr3.2.2, hr9k.2.2]
    · have c4 := redClause avoidR [27, 27, 11, 11, 4, 4, 3, 3, 3, 3, 3] 99
        (by decide) (by decide) (by decide)
      have hr2 := forceTwo (blueOfNotRed (by decide) (by decide) fun hr4 => by
        simp [hr27.2.2, hrk.2.2, hr4.2.2, hr3.2.2, hr9k.2.2] at c4)
      exact red_blocks avoidR hr27 hrk hr2 hr9k (m := 2) (p := 3) (q := 6) rfl rfl
    · exact red_blocks avoidR hr3 hrk hr27 hr9k (m := 9) (p := 0) (q := 3) rfl rfl
    · exact red_blocks avoidR hr3 hrk hr27 hr9k (m := 8) (p := 3) (q := 2) rfl rfl
    · have c4 := redClause avoidR [27, 27, 27, 14, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3] 126
        (by decide) (by decide) (by decide)
      have hr2 := forceTwo (blueOfNotRed (by decide) (by decide) fun hr4 => by
        simp [hr27.2.2, hrk.2.2, hr4.2.2, hr3.2.2, hr9k.2.2] at c4)
      exact red_blocks avoidR hr27 hrk hr2 hr9k (m := 2) (p := 4) (q := 8) rfl rfl

private def intervalColour (k x : ℕ) : Bool := decide (3 ≤ x ∧ x < 3 * k)

private theorem redSumBound {u : List ℕ} (h : ∀ x ∈ u, 3 ≤ x) :
    3 * u.length ≤ u.sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := h a (by simp)
    have hu := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem blueRange {k x : ℕ} (h : InColour (9 * k - 1) (intervalColour k) false x) :
    x ≤ 2 ∨ 3 * k ≤ x := by
  have hn : ¬ (3 ≤ x ∧ x < 3 * k) := by simpa [intervalColour] using h.2.2
  omega

private def scaled (x : ℕ) : ℚ := 2 * (1 / (x : ℚ))

private theorem scaled_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : scaled y ≤ scaled x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hx' hxy') (by norm_num)

private theorem scaled_lt {x y : ℕ} (hx : 0 < x) (hxy : x < y) : scaled y < scaled x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) < y := by exact_mod_cast hxy
  exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hx' hxy') (by norm_num)

private def smallPart (x : ℕ) : ℤ := if x = 1 then 2 else if x = 2 then 1 else 0

private def remainder (x : ℕ) : ℚ := scaled x - smallPart x

private theorem remainder_small {x : ℕ} (hp : 0 < x) (hs : x ≤ 2) :
    remainder x = 0 := by
  have hx : x = 1 ∨ x = 2 := by omega
  rcases hx with rfl | rfl <;> norm_num [remainder, smallPart, scaled]

private theorem remainder_large {x : ℕ} (hx : 3 ≤ x) : remainder x = scaled x := by
  have h1 : x ≠ 1 := by omega
  have h2 : x ≠ 2 := by omega
  simp [remainder, smallPart, h1, h2]

private theorem scaled_pos {x : ℕ} (hp : 0 < x) : 0 < scaled x := by
  have hp' : (0 : ℚ) < x := by exact_mod_cast hp
  exact mul_pos (by norm_num) (one_div_pos.mpr hp')

private theorem remainder_bounds {x k : ℕ} (hk : 4 ≤ k) (hp : 0 < x)
    (hx : x ≤ 2 ∨ 3 * k ≤ x) : 0 ≤ remainder x ∧ remainder x ≤ 1 / 6 := by
  rcases hx with hs | hl
  · rw [remainder_small hp hs]
    norm_num
  · rw [remainder_large (by omega)]
    refine ⟨(scaled_pos hp).le, ?_⟩
    calc
      scaled x ≤ scaled 12 := scaled_le (by decide) (by omega)
      _ = 1 / 6 := by norm_num [scaled]

private theorem noBlueTuple {k a b c v : ℕ} (hk : 4 ≤ k)
    (ha : InColour (9 * k - 1) (intervalColour k) false a)
    (hb : InColour (9 * k - 1) (intervalColour k) false b)
    (hc : InColour (9 * k - 1) (intervalColour k) false c)
    (hv : InColour (9 * k - 1) (intervalColour k) false v)
    (heq : scaled a + scaled b + scaled c = scaled v) : False := by
  rcases blueRange hv with hvs | hvl
  · have sva : scaled v ≤ 2 := by
      simpa [scaled] using scaled_le (x := 1) (by decide) hv.1
    by_cases allSmall : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2
    · have s2 : scaled 2 = 1 := by norm_num [scaled]
      linarith [scaled_le ha.1 allSmall.1, scaled_le hb.1 allSmall.2.1,
        scaled_le hc.1 allSmall.2.2]
    -- Any large denominator makes the total residual positive and less than one.
    have ba := remainder_bounds hk ha.1 (blueRange ha)
    have bb := remainder_bounds hk hb.1 (blueRange hb)
    have bc := remainder_bounds hk hc.1 (blueRange hc)
    let rem := remainder a + remainder b + remainder c
    have hpos : 0 < rem := by
      have hl : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c := by omega
      dsimp [rem]
      rcases hl with hla | hlb | hlc
      · rw [remainder_large hla]
        linarith [scaled_pos ha.1, bb.1, bc.1]
      · rw [remainder_large hlb]
        linarith [ba.1, scaled_pos hb.1, bc.1]
      · rw [remainder_large hlc]
        linarith [ba.1, bb.1, scaled_pos hc.1]
    have hlt : rem < 1 := by
      dsimp [rem]
      linarith [ba.2, bb.2, bc.2]
    let delta := smallPart v - smallPart a - smallPart b - smallPart c
    have hdelta : (delta : ℚ) = rem := by
      have hvs' := remainder_small hv.1 hvs
      dsimp [delta, rem, remainder]
      unfold remainder at hvs'
      push_cast
      linarith
    have dlo : 0 < delta := by exact_mod_cast (hdelta ▸ hpos : (0 : ℚ) < delta)
    have dhi : delta < 1 := by exact_mod_cast (hdelta ▸ hlt : (delta : ℚ) < 1)
    omega
  · have ha' := scaled_lt ha.1 (show a < 9 * k by have := ha.2.1; omega)
    have hb' := scaled_lt hb.1 (show b < 9 * k by have := hb.2.1; omega)
    have hc' := scaled_lt hc.1 (show c < 9 * k by have := hc.2.1; omega)
    have hv' := scaled_le (by omega) hvl
    have hscale : 3 * scaled (9 * k) = scaled (3 * k) := by
      have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
      unfold scaled
      push_cast
      field_simp
      norm_num
    linarith

private theorem lower {k : ℕ} (hk : 4 ≤ k) : ¬ ForcesThree k (9 * k - 1) := by
  intro forces
  rcases forces (intervalColour k) with ⟨u, v, hlen, hsum, hred, hv⟩ |
    ⟨u, v, hlen, hsum, hblue, hv⟩
  · have hmin := redSumBound (u := u) (fun x hx => by
      have hr : 3 ≤ x ∧ x < 3 * k := by simpa [intervalColour] using (hred x hx).2.2
      exact hr.1)
    have hr : 3 ≤ v ∧ v < 3 * k := by simpa [intervalColour] using hv.2.2
    omega
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
    apply noBlueTuple hk (hblue a (by simp)) (hblue b (by simp)) (hblue c (by simp)) hv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    unfold scaled
    rw [← hsum]
    ring

private theorem forces_mono {k m n : ℕ} (hmn : m ≤ n) (h : ForcesThree k m) :
    ForcesThree k n := by
  intro colour
  have widen {b x} (hx : InColour m colour b x) : InColour n colour b x :=
    ⟨hx.1, hx.2.1.trans hmn, hx.2.2⟩
  rcases h colour with ⟨u, v, hl, hs, hu, hv⟩ | ⟨u, v, hl, hs, hu, hv⟩
  · exact Or.inl ⟨u, v, hl, hs, fun x hx => widen (hu x hx), widen hv⟩
  · exact Or.inr ⟨u, v, hl, hs, fun x hx => widen (hu x hx), widen hv⟩

/-- The least forcing endpoint with three reciprocal summands is `9 * k` for every `k ≥ 4`. -/
public theorem exactEndpointThree {k : ℕ} (hk : 4 ≤ k) :
    ForcesThree k (9 * k) ∧ ∀ n < 9 * k, ¬ ForcesThree k n :=
  ⟨upper hk, fun n hn h => lower hk (forces_mono (show n ≤ 9 * k - 1 by omega) h)⟩

end GaiserZavhorodko
