/- GID: D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Red Schur triples or blue unit-fraction solutions on [1,3l] for l >= 98. -/

module

public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-summand case of Gaiser–Zavhorodko Open Problem 5.1 -/

namespace GaiserZavhorodko

/-- The interval and colour conditions for a single entry. -/
private def hasColour (bound : ℕ) (colour : ℕ → Bool) (b : Bool) (n : ℕ) : Prop :=
  0 < n ∧ n ≤ bound ∧ colour n = b

/-- A block of `m` copies of denominator `d` contributes `m / d`. -/
private theorem block_sum (m d : ℕ) :
    ((List.replicate m d).map (fun u : ℕ => (1 : ℚ) / u)).sum = (m : ℚ) / d := by
  simp [div_eq_mul_inv, nsmul_eq_mul]

private theorem div_of_count {m d k : ℕ} (hd : 0 < d) (hk : 0 < k) (h : k * m = d) :
    (m : ℚ) / d = 1 / (k : ℚ) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  field_simp
  exact_mod_cast (Nat.mul_comm m k).trans h

private theorem two_blocks {l v m n a b : ℕ} {blue : ℕ → Prop}
    (avoid : ∀ v, blue v → ∀ u : List ℕ, u.length = l →
      (∀ d ∈ u, blue d) → (u.map (fun d : ℕ => (1 : ℚ) / d)).sum ≠ (1 : ℚ) / v)
    (hv : blue v) (ha : blue a) (hb : blue b) (hlen : m + n = l)
    (hsum : (m : ℚ) / a + (n : ℚ) / b = 1 / (v : ℚ)) : False := by
  apply avoid v hv (List.replicate m a ++ List.replicate n b)
  · simpa using hlen
  · intro d hd
    simp only [List.mem_append] at hd
    rcases hd with hd | hd
    · simpa [List.eq_of_mem_replicate hd] using ha
    · simpa [List.eq_of_mem_replicate hd] using hb
  · simpa only [List.map_append, List.sum_append, block_sum] using hsum

private theorem forcing {l : ℕ} (hl : 98 ≤ l) (colour : ℕ → Bool)
    (noRed : ∀ a b, hasColour (3 * l) colour true a → hasColour (3 * l) colour true b →
      ¬ hasColour (3 * l) colour true (a + b))
    (noBlue : ∀ v, hasColour (3 * l) colour false v → ∀ u : List ℕ, u.length = l →
      (∀ d ∈ u, hasColour (3 * l) colour false d) →
      (u.map (fun d : ℕ => (1 : ℚ) / d)).sum ≠ (1 : ℚ) / v) : False := by
  let red := hasColour (3 * l) colour true
  let blue := hasColour (3 * l) colour false
  have chooseColour (n : ℕ) (hp : 0 < n) (hb : n ≤ 3 * l) : red n ∨ blue n := by
    cases hc : colour n
    · exact Or.inr ⟨hp, hb, hc⟩
    · exact Or.inl ⟨hp, hb, hc⟩
  have forceRed (n : ℕ) (hp : 0 < n) (hb : n ≤ 3 * l) (h : ¬ blue n) : red n :=
    (chooseColour n hp hb).resolve_right h
  have forceBlue (n : ℕ) (hp : 0 < n) (hb : n ≤ 3 * l) (h : ¬ red n) : blue n :=
    (chooseColour n hp hb).resolve_left h
  have plusBlue {a b : ℕ} (ha : red a) (hb : red b) (h : a + b ≤ 3 * l) : blue (a + b) :=
    forceBlue _ (Nat.add_pos_left ha.1 b) h (noRed a b ha hb)
  have minusBlue {a b : ℕ} (ha : red a) (hb : red b) (h : b < a) : blue (a - b) := by
    apply forceBlue _ (by omega) (Nat.le_trans (Nat.sub_le ..) ha.2.1)
    intro hd
    exact noRed (a - b) b hd hb (by simpa [Nat.sub_add_cancel (Nat.le_of_lt h)] using ha)
  have scaledRed {v : ℕ} (hv : blue v) (hb : v * l ≤ 3 * l) : red (v * l) := by
    have hp : 0 < v * l := Nat.mul_pos hv.1 (by omega)
    apply forceRed _ hp hb
    intro hd
    apply noBlue v hv (List.replicate l (v * l)) (by simp)
    · intro d hd'
      simpa [List.eq_of_mem_replicate hd'] using hd
    · simpa only [block_sum] using div_of_count hp hv.1 rfl
  rcases chooseColour 1 (by omega) (by omega) with hOne | hOne
  · have hTwo : blue 2 := plusBlue hOne hOne (by omega)
    have middleRed {s : ℕ} (hs : 0 < s) (hsl : s < l) (hb : blue (6 * s)) :
        red (3 * (l - s)) := by
      have hp : 0 < 3 * (l - s) := by omega
      apply forceRed _ hp (by omega)
      intro hmid
      apply two_blocks noBlue hTwo hb hmid (m := s) (n := l - s) (by omega)
      rw [div_of_count hb.1 (by decide : 0 < 6) rfl,
        div_of_count hp (by decide : 0 < 3) rfl]
      norm_num
    have sixRed {d s : ℕ} (hd : red (3 * d)) (hsd : d ≤ s) (hsl : s + d < l)
        (hhalf : 2 * s ≤ l) (hpar : (l - s) % 2 = d % 2) : red (6 * s) := by
      have hdpos : 0 < 3 * d := hd.1
      have hs : 0 < s := by omega
      apply forceRed _ (by omega) (by omega)
      intro hb
      have hm := middleRed hs (by omega) hb
      let a := 3 * (l - s) - 3 * d
      let b := 3 * (l - s) + 3 * d
      have ha : blue a := minusBlue hm hd (by omega)
      have hb' : blue b := plusBlue hm hd (by omega)
      have ha6 : 6 * (a / 6) = a := by dsimp [a]; omega
      have hb6 : 6 * (b / 6) = b := by dsimp [b]; omega
      let u := List.replicate s (6 * s) ++ List.replicate (a / 6) a ++ List.replicate (b / 6) b
      apply noBlue 2 hTwo u
      · simp only [u, List.length_append, List.length_replicate]
        dsimp [a,b] at *
        omega
      · intro n hn
        simp only [u, List.mem_append] at hn
        rcases hn with (hn | hn) | hn
        · simpa [List.eq_of_mem_replicate hn] using hb
        · simpa [List.eq_of_mem_replicate hn] using ha
        · simpa [List.eq_of_mem_replicate hn] using hb'
      · simp only [u, List.map_append, List.sum_append, block_sum]
        rw [div_of_count hb.1 (by decide : 0 < 6) rfl,
          div_of_count ha.1 (by decide : 0 < 6) ha6,
          div_of_count hb'.1 (by decide : 0 < 6) hb6]
        norm_num
    have evenBlue {d : ℕ} (he : l % 2 = 0) (hd : 0 < d) (h : 2 * d < l) :
        blue (3 * d) := by
      apply forceBlue _ (by omega) (by omega)
      intro hr
      have hdouble := sixRed hr (s := d) (by omega) (by omega) (by omega) (by omega)
      exact noRed _ _ hr hr (by
        convert hdouble using 1
        omega)
    have twelveBlue {d : ℕ} (hd : 0 < d) (h : 12 * d ≤ l - 2) : blue (12 * d) := by
      by_cases he : l % 2 = 0
      · convert evenBlue (d := 4 * d) he (by omega) (by omega) using 1
        omega
      apply forceBlue _ (by omega) (by omega)
      intro hr
      have hr' : red (3 * (4 * d)) := by simpa [← Nat.mul_assoc] using hr
      have ha := sixRed hr' (s := 4 * d + 1) (by omega) (by omega) (by omega) (by omega)
      have hb := sixRed hr' (s := 6 * d + 1) (by omega) (by omega) (by omega) (by omega)
      exact noRed _ _ ha hr (by
        convert hb using 1
        omega)
    -- Choose one of the two highest multiples of 16 below the upper endpoint.
    let q := (3 * l - 2) / 16
    let j := if q % 3 = 0 then q - 1 else q
    let y := 16 * j
    have hylo : 3 * l - 33 ≤ y := by dsimp [y,j,q]; split <;> omega
    have hyhi : y ≤ 3 * l - 2 := by dsimp [y,j,q]; split <;> omega
    have hymod : y % 3 ≠ 0 := by dsimp [y,j,q]; split <;> omega
    let t := l - (y + 1) / 3
    have ht : 1 ≤ t ∧ t ≤ 11 := by dsimp [t]; omega
    have hyclose : y + 1 = 3 * (l - t) ∨ y = 3 * (l - t) + 1 := by dsimp [t]; omega
    have htBlue : blue (6 * t) := by
      by_cases he : l % 2 = 0
      · convert evenBlue (d := 2 * t) he (by omega) (by omega) using 1
        omega
      have hye : y % 2 = 0 := by dsimp [y]; omega
      have hte : t % 2 = 0 := by omega
      convert twelveBlue (d := t / 2) (by omega) (by omega) using 1
      omega
    have hm := middleRed (by omega) (by omega) htBlue
    have hy : blue y := by
      rcases hyclose with h | h
      · convert minusBlue hm hOne (by omega) using 1
        omega
      · simpa [h] using plusBlue hm hOne (by omega)
    have h48 : blue 48 := twelveBlue (d := 4) (by decide) (by omega)
    have h96 : blue 96 := twelveBlue (d := 8) (by decide) (by omega)
    -- Merge zero, one, or two pairs in the six - copy block on 96.
    let merges := (6 + 5 * j + 3 - l % 3) % 3
    let s := 6 - merges
    have hmerges : merges ≤ 2 := by dsimp [merges]; omega
    have hsmall : 4 ≤ s ∧ s ≤ 6 := by dsimp [s]; omega
    have hbudget : 5 * j + s < l := by dsimp [y] at hyhi; omega
    have hmod : (l - s - 5 * j) % 3 = 0 := by dsimp [s,merges] at *; omega
    let x := 8 * (l - s - 5 * j)
    have hxpos : 0 < x := by dsimp [x]; omega
    have hx24 : x % 24 = 0 := by dsimp [x]; omega
    have hxle : x ≤ l - 2 := by
      have hlinear : 2 * x ≤ l + 101 := by dsimp [x,y] at *; omega
      by_cases h105 : 105 ≤ l
      · omega
      · omega
    have hx : blue x := by
      convert twelveBlue (d := x / 12) (by omega) (by omega) using 1
      omega
    let u := List.replicate merges 48 ++ List.replicate (6 - 2 * merges) 96 ++
      List.replicate (l - s - 5 * j) x ++ List.replicate (5 * j) y
    apply noBlue 2 hTwo u
    · simp only [u, List.length_append, List.length_replicate]
      dsimp [s] at *
      omega
    · intro n hn
      simp only [u, List.mem_append] at hn
      rcases hn with ((hn | hn) | hn) | hn
      · simpa [List.eq_of_mem_replicate hn] using h48
      · simpa [List.eq_of_mem_replicate hn] using h96
      · simpa [List.eq_of_mem_replicate hn] using hx
      · simpa [List.eq_of_mem_replicate hn] using hy
    · simp only [u, List.map_append, List.sum_append, block_sum]
      rw [div_of_count hxpos (by decide : 0 < 8) rfl]
      have hjpos : 0 < j := by dsimp [y] at hylo; omega
      have hj : (j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hjpos)
      have hmcount : 6 - 2 * merges + 2 * merges = 6 := by omega
      have hmcast : ((6 - 2 * merges : ℕ) : ℚ) + 2 * (merges : ℚ) = 6 := by
        exact_mod_cast hmcount
      have hycast : ((5 * j : ℕ) : ℚ) / (y : ℚ) = 5 / 16 := by
        simp only [y, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
      rw [hycast]
      linarith
  · have hlRed := scaledRed hOne (by omega : 1 * l ≤ 3 * l)
    have hlRed : red l := by simpa using hlRed
    have h2l : blue (2 * l) := by
      convert plusBlue hlRed hlRed (by omega) using 1
      omega
    have hTwo : red 2 := by
      apply forceRed _ (by omega) (by omega)
      intro hb
      have hr := scaledRed hb (by omega)
      exact Bool.noConfusion (hr.2.2.symm.trans h2l.2.2)
    have paired {r : ℕ} (hr : red r) (hrl : r < l) (hpar : r % 2 = l % 2) : False := by
      have ha := minusBlue hlRed hr hrl
      have hb := plusBlue hlRed hr (by omega)
      have ha2 : 2 * ((l - r) / 2) = l - r := by omega
      have hb2 : 2 * ((l + r) / 2) = l + r := by omega
      apply two_blocks noBlue hOne ha hb (m := (l - r) / 2) (n := (l + r) / 2) (by omega)
      rw [div_of_count ha.1 (by decide : 0 < 2) ha2,
        div_of_count hb.1 (by decide : 0 < 2) hb2]
      norm_num
    by_cases he : l % 2 = 0
    · exact paired hTwo (by omega) (by omega)
    rcases chooseColour 3 (by omega) (by omega) with hThree | hThree
    · exact paired hThree (by omega) (by omega)
    have h3l : red (3 * l) := scaledRed hThree (by omega)
    have hr : red (3 * (l - 2)) := by
      have hp : 0 < 3 * (l - 2) := by omega
      apply forceRed _ hp (by omega)
      intro hb
      apply two_blocks noBlue hOne hThree hb (m := 2) (n := l - 2) (by omega)
      rw [div_of_count hp (by decide : 0 < 3) rfl]
      norm_num
    have hSix : blue 6 := by
      convert minusBlue h3l hr (by omega) using 1
      omega
    have hr' : red (2 * (l - 3)) := by
      have hp : 0 < 2 * (l - 3) := by omega
      apply forceRed _ hp (by omega)
      intro hb
      apply two_blocks noBlue hOne hSix hb (m := 3) (n := l - 3) (by omega)
      rw [div_of_count hp (by decide : 0 < 2) rfl]
      norm_num
    exact noRed _ _ hlRed hr' (by
        convert hr using 1
        omega)

/-- The `k = 2` branch of Gaiser–Zavhorodko Open Problem 5.1, for every
`l ≥ 98`. The colouring is read only on `[1, 3 * l]`; true is red and false
is blue. The list consists of exactly the blue summands, with repetition allowed. -/
public theorem result (l : ℕ) (hl : 98 ≤ l) (colour : ℕ → Bool) :
    (∃ a b : ℕ, (0 < a ∧ a ≤ 3 * l ∧ colour a = true) ∧
      (0 < b ∧ b ≤ 3 * l ∧ colour b = true) ∧
      (0 < a + b ∧ a + b ≤ 3 * l ∧ colour (a + b) = true)) ∨
    (∃ v : ℕ, (0 < v ∧ v ≤ 3 * l ∧ colour v = false) ∧ ∃ u : List ℕ,
      u.length = l ∧ (∀ d ∈ u, 0 < d ∧ d ≤ 3 * l ∧ colour d = false) ∧
      (u.map (fun d : ℕ => (1 : ℚ) / d)).sum = (1 : ℚ) / v) := by
  classical
  by_contra h
  apply forcing hl colour
  · intro a b ha hb hab
    exact h (Or.inl ⟨a, b, ha, hb, hab⟩)
  · intro v hv u hlen hu hsum
    exact h (Or.inr ⟨v, hv, u, hlen, hu, hsum⟩)

end GaiserZavhorodko
