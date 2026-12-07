/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Three sharp cuts characterize the XOR laws of equal four-label marginals. -/

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts

noncomputable section

open Convexity

/-- Constructive feasibility of three complementary edge splits in the four-label case. -/
private theorem split_of_cuts (p₀ p₁ p₂ p₃ a b c : ℝ)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hT : 2 * (a+b+c) ≤ p₀+p₁+p₂+p₃)
    (h₁₀ : b+c ≤ p₀+p₁) (h₁₁ : b+c ≤ p₂+p₃)
    (h₂₀ : a+c ≤ p₀+p₂) (h₂₁ : a+c ≤ p₁+p₃)
    (h₃₀ : a+b ≤ p₀+p₃) (h₃₁ : a+b ≤ p₁+p₂) :
    ∃ x y z : ℝ, (0 ≤ x ∧ x ≤ a) ∧ (0 ≤ y ∧ y ≤ b) ∧ (0 ≤ z ∧ z ≤ c) ∧
      x+y+z ≤ p₀ ∧ x+(b-y)+(c-z) ≤ p₁ ∧ (a-x)+y+(c-z) ≤ p₂ ∧ (a-x)+(b-y)+z ≤ p₃ := by
  let x := max (max 0 (a-p₂)) (max (a-p₃) ((2*a+b+c-p₂-p₃)/2))
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx2 : a-p₂ ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx3 : a-p₃ ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxB : (2*a+b+c-p₂-p₃)/2 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hxa : x ≤ a := by
    simp only [x, max_le_iff]
    constructor <;> constructor <;> linarith
  have hxp0 : x ≤ p₀ := by
    simp only [x, max_le_iff]
    constructor <;> constructor <;> linarith
  have hxp1 : x ≤ p₁ := by
    simp only [x, max_le_iff]
    constructor <;> constructor <;> linarith
  have hxU : x ≤ (p₀+p₁-b-c)/2 := by
    simp only [x, max_le_iff]
    constructor <;> constructor <;> linarith
  let upper := p₀-x
  let lower := x+b+c-p₁
  let vLower := a+b-p₃-x
  let vUpper := p₂-a-c+x
  let v := max (max vLower (-upper)) (max (lower-2*c) (-c))
  have hvA : vLower ≤ v := le_trans (le_max_left _ _) (le_max_left _ _)
  have hvB : -upper ≤ v := le_trans (le_max_right _ _) (le_max_left _ _)
  have hvC : lower-2*c ≤ v := le_trans (le_max_left _ _) (le_max_right _ _)
  have hvD : -c ≤ v := le_trans (le_max_right _ _) (le_max_right _ _)
  have hvUpper : v ≤ vUpper := by
    simp only [v, vUpper, vLower, lower, upper, max_le_iff]
    constructor <;> constructor <;> linarith
  have hvUp : v ≤ upper := by
    simp only [v, vLower, lower, upper, max_le_iff]
    constructor <;> constructor <;> linarith
  have hvCross : v ≤ 2*b-lower := by
    simp only [v, vLower, lower, upper, max_le_iff]
    constructor <;> constructor <;> linarith
  have hvb : v ≤ b := by
    simp only [v, vLower, lower, upper, max_le_iff]
    constructor <;> constructor <;> linarith
  let u := max (max lower v) (-v)
  have huL : lower ≤ u := le_trans (le_max_left _ _) (le_max_left _ _)
  have huV : v ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
  have humnV : -v ≤ u := le_max_right _ _
  have huU : u ≤ upper := by
    simp only [u, max_le_iff]
    refine ⟨⟨?_, hvUp⟩, by linarith⟩
    dsimp [lower, upper]
    linarith
  have huY : u ≤ 2*b-v := by
    simp only [u, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have huZ : u ≤ 2*c+v := by
    simp only [u, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  dsimp [upper, lower, vLower, vUpper] at huL huU hvA hvUpper
  refine ⟨x, (u+v)/2, (u-v)/2, ⟨hx0, hxa⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Evaluate the pinned finite XOR on the four Pauli labels. -/
private theorem xor_four (i k : Fin 4) :
    i ^^^ k = (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] :
      Fin 4 → Fin 4 → Fin 4) i k := by
  fin_cases i <;> fin_cases k <;> decide

private abbrev Distribution := Fin 4 → ℝ

/-- A nonnegative joint table with two prescribed equal marginals and prescribed XOR law. -/
def IsCoupling (p q : Distribution) (m : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ i j, 0 ≤ m i j) ∧ (∀ i, (∑ j, m i j) = p i) ∧
  (∀ j, (∑ i, m i j) = p j) ∧
  ∀ k, (∑ i, m i (i ^^^ k)) = q k

/-- These three cut bounds characterize all XOR laws with equal Pauli marginals. -/
theorem exists_coupling_iff (P Q : StdSimplex ℝ (Fin 4)) :
    (∃ m, IsCoupling P.weights Q.weights m) ↔
    ∀ k : Fin 4, k ≠ 0 →
      1-Q.weights 0-Q.weights k ≤
        2 * min (P.weights 0+P.weights k) (1-P.weights 0-P.weights k) := by
  let p : Distribution := P.weights
  let q : Distribution := Q.weights
  change (∃ m, IsCoupling p q m) ↔
    ∀ k : Fin 4, k ≠ 0 → 1-q 0-q k ≤ 2 * min (p 0+p k) (1-p 0-p k)
  have hp : ∀ i, 0 ≤ p i := P.nonneg
  have hq : ∀ i, 0 ≤ q i := Q.nonneg
  have hpS : ∑ i, p i = 1 := by
    change ∑ i, P.weights i = 1
    rw [← P.total, Finsupp.sum_fintype]
    intro _
    rfl
  have hqS : ∑ i, q i = 1 := by
    change ∑ i, Q.weights i = 1
    rw [← Q.total, Finsupp.sum_fintype]
    intro _
    rfl
  norm_num [Fin.sum_univ_four] at hpS hqS
  constructor
  · rintro ⟨m, hn, hr, hc, hdiff⟩ k hk
    have hR0 := hr 0
    have hR1 := hr 1
    have hR2 := hr 2
    have hR3 := hr 3
    have hC0 := hc 0
    have hC1 := hc 1
    have hC2 := hc 2
    have hC3 := hc 3
    have hX := hdiff 1
    have hY := hdiff 2
    have hZ := hdiff 3
    norm_num [Fin.sum_univ_four, xor_four] at hR0 hR1 hR2 hR3 hC0 hC1 hC2 hC3 hX hY hZ
    have scale (x a b : ℝ) (ha : x ≤ 2*a) (hb : x ≤ 2*b) : x ≤ 2*min a b := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]
        exact ha
      · rw [min_eq_right hab]
        exact hb
    fin_cases k
    · simp at hk
    · change 1-q 0-q 1 ≤ 2 * min (p 0+p 1) (1-p 0-p 1)
      exact scale _ _ _ (by linarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1])
        (by linarith [hn 2 2, hn 2 3, hn 3 2, hn 3 3])
    · change 1-q 0-q 2 ≤ 2 * min (p 0+p 2) (1-p 0-p 2)
      exact scale _ _ _ (by linarith [hn 0 0, hn 0 2, hn 2 0, hn 2 2])
        (by linarith [hn 1 1, hn 1 3, hn 3 1, hn 3 3])
    · change 1-q 0-q 3 ≤ 2 * min (p 0+p 3) (1-p 0-p 3)
      exact scale _ _ _ (by linarith [hn 0 0, hn 0 3, hn 3 0, hn 3 3])
        (by linarith [hn 1 1, hn 1 2, hn 2 1, hn 2 2])
  · intro hc
    have hc1 := hc 1 (by decide)
    have hc2 := hc 2 (by decide)
    have hc3 := hc 3 (by decide)
    have cutLeft (k : Fin 4) (h : 1-q 0-q k ≤ 2*min (p 0+p k) (1-p 0-p k)) :
        1-q 0-q k ≤ 2*(p 0+p k) :=
      le_trans h (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    have cutRight (k : Fin 4) (h : 1-q 0-q k ≤ 2*min (p 0+p k) (1-p 0-p k)) :
        1-q 0-q k ≤ 2*(1-p 0-p k) :=
      le_trans h (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    have h10 := cutLeft 1 hc1
    have h11 := cutRight 1 hc1
    have h20 := cutLeft 2 hc2
    have h21 := cutRight 2 hc2
    have h30 := cutLeft 3 hc3
    have h31 := cutRight 3 hc3
    let a := q 1 / 2
    let b := q 2 / 2
    let c := q 3 / 2
    obtain ⟨x,y,z,hx,hy,hz,h0,h1,h2,h3⟩ :=
      split_of_cuts (p 0) (p 1) (p 2) (p 3) a b c
        (hp _) (hp _) (hp _) (hp _)
        (div_nonneg (hq _) (by norm_num)) (div_nonneg (hq _) (by norm_num))
        (div_nonneg (hq _) (by norm_num))
        (by dsimp [a,b,c]; linarith [hq 0])
        (by dsimp [b,c]; linarith) (by dsimp [b,c]; linarith)
        (by dsimp [a,c]; linarith) (by dsimp [a,c]; linarith)
        (by dsimp [a,b]; linarith) (by dsimp [a,b]; linarith)
    let m : Matrix (Fin 4) (Fin 4) ℝ :=
      !![p 0-(x+y+z), x, y, z;
         x, p 1-(x+(b-y)+(c-z)), c-z, b-y;
         y, c-z, p 2-((a-x)+y+(c-z)), a-x;
         z, b-y, a-x, p 3-((a-x)+(b-y)+z)]
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [m] <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
    · intro i
      fin_cases i <;> norm_num [m, Fin.sum_univ_four] <;> ring
    · intro j
      fin_cases j <;> norm_num [m, Fin.sum_univ_four] <;> ring
    · intro k
      fin_cases k <;> norm_num [m, xor_four, Fin.sum_univ_four, a, b, c] <;> linarith

end

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts
