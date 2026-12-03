/- GID: D5/S3/Observer/Conditioning/SixPhaseCrossBlindness
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SixPhaseCrossBlindness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A six-phase cross-correlation has half-turn symmetry exactly when the two inputs share no odd Fourier mode. -/
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace D5.S3.Observer.Conditioning.SixPhaseCrossBlindness

/-- The half-turn difference of the ordered lag histogram of two arrays. -/
def discrepancy (a b : Fin 6 → ℝ) (j : Fin 6) : ℝ :=
  ∑ k, a k * (b (k + j) - b (k + j + 3))

/-- A signed parity reading and two real coordinates of the first frequency. -/
def parity (a : Fin 6 → ℝ) : ℝ := a 0 - a 3 + (a 4 - a 1) + (a 2 - a 5)
def cosine (a : Fin 6 → ℝ) : ℝ := 2*(a 0-a 3) - (a 4-a 1) - (a 2-a 5)
def sine (a : Fin 6 → ℝ) : ℝ := (a 2-a 5) - (a 4-a 1)

/-- The first complex Fourier moment vanishes in both Cartesian coordinates. -/
def firstSilent (a : Fin 6 → ℝ) : Prop := cosine a = 0 ∧ sine a = 0

private theorem even_readings (a b : Fin 6 → ℝ) :
    let g := discrepancy a b
    g 0 + g 2 + g 4 = parity a * parity b ∧
    2*(2*g 0-g 2-g 4) = cosine a * cosine b + 3*sine a * sine b ∧
    2*(g 2-g 4) = cosine a * sine b - sine a * cosine b := by
  dsimp only
  constructor
  · norm_num [discrepancy, Fin.sum_univ_succ, parity, Fin.reduceFinMk]
    ring
  constructor <;> norm_num [discrepancy, Fin.sum_univ_succ, cosine, sine, Fin.reduceFinMk] <;> ring

private theorem opposite (a b : Fin 6 → ℝ) (j : Fin 6) :
    discrepancy a b (j+3) = -discrepancy a b j := by
  fin_cases j <;> norm_num [discrepancy, Fin.sum_univ_succ, Fin.reduceFinMk] <;> ring

private theorem product_zero {x y u v : ℝ}
    (h : x*u+3*y*v = 0) (k : x*v-y*u = 0) :
    (x=0 ∧ y=0) ∨ (u=0 ∧ v=0) := by
  have norm : (x^2 + 3*y^2) * (u^2 + 3*v^2) = 0 := by
    calc
      _ = (x*u+3*y*v)^2 + 3*(x*v-y*u)^2 := by ring
      _ = 0 := by rw [h,k]; norm_num
  rcases mul_eq_zero.mp norm with h₁ | h₂
  · left
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y, sq_eq_zero_iff (a := x), sq_eq_zero_iff (a := y)]
  · right
    constructor <;> nlinarith [sq_nonneg u,sq_nonneg v, sq_eq_zero_iff (a := u), sq_eq_zero_iff (a := v)]

/-- All lag masses agree with their opposite exactly when parity transfer vanishes
and at least one input has zero first harmonic. Both input arrays may be signed. -/
theorem cross_blind_iff (a b : Fin 6 → ℝ) :
    (∀ j, discrepancy a b j = 0) ↔
    parity a * parity b = 0 ∧ (firstSilent a ∨ firstSilent b) := by
  obtain ⟨p,r,i⟩ := even_readings a b
  constructor
  · intro hz
    simp only [hz, mul_zero, add_zero, sub_self] at p r i
    exact ⟨by linarith, product_zero (by linarith) (by linarith)⟩
  · rintro ⟨hp, ha | hb⟩
    all_goals
      first | obtain ⟨hc,hs⟩ := ha | obtain ⟨hc,hs⟩ := hb
      rw [hc,hs] at r i
      rw [hp] at p
      have z0 : discrepancy a b 0 = 0 := by linarith
      have z2 : discrepancy a b 2 = 0 := by linarith
      have z4 : discrepancy a b 4 = 0 := by linarith
      have z3 := opposite a b 0
      have z5 := opposite a b 2
      have z1 := opposite a b 4
      rw [z0] at z3
      rw [z2] at z5
      rw [z4] at z1
      norm_num [Fin.reduceFinMk] at z3 z5 z1
      intro j
      fin_cases j <;> assumption

end D5.S3.Observer.Conditioning.SixPhaseCrossBlindness
