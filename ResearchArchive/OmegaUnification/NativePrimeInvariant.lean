import NativePrimeUnequal
namespace NativePrimeInvariant
open NativePrimeOrderNoise NativePrimeSigned NativePrimeSignedOrder NativePrimeUnequal
open NativeWords NativeGainRH Quaternion Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def fits (x y ε : ℝ) (p : Q) :=
  normSq p = 1 ∧ ∀ i, |obs (rotor x y) i-obs p i| ≤ ε ∧ |obs (rev x y) i-obs p i| ≤ ε

def mid (x y : ℝ) := signed x*signed y/2

theorem stability {x y ε : ℝ} {p : Q} (h : fits x y ε p) :
    |tag p - mid x y| + |mid x y| ≤ ε := by
  have a := h.2 0
  change |tag (rotor x y)-tag p| ≤ ε ∧ |tag (rev x y)-tag p| ≤ ε at a
  rw [NativePrimeSignedOrder.forward,backward,abs_le,abs_le] at a
  unfold mid
  rw [← le_sub_iff_add_le,abs_le]
  rcases le_total 0 (signed x*signed y/2) with b|b
  · rw [abs_of_nonneg b]
    constructor <;> linarith
  · rw [abs_of_nonpos b]
    constructor <;> linarith

theorem lock {x y : ℝ} {p : Q} (h : fits x y |mid x y| p) :
    tag p = mid x y := by
  have a := stability h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))

theorem attained (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    ∃ p, fits x y |mid x y| p := by
  apply (sharpImage x y _ hx hy).mpr
  rw [mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem invariantRH (p : ℕ → Q)
    (hp : ∀ᶠ n in atTop, fits (squareError n) (squareError n)
      |mid (squareError n) (squareError n)| (p n)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |tag (p n)| ≤ (C*windowRate n)^2/2) ↔
    RiemannHypothesis := by
  have e : ∀ᶠ n in atTop, ∀ E : ℝ, |tag (p n)| ≤ E ↔
      overlap (squareError n) (squareError n) E := by
    filter_upwards [hp,vanishes.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n a b
    intro E
    rw [lock a,mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      sharp _ _ _ (le_of_lt b) (le_of_lt b)]
    constructor <;> intro z <;> linarith
  rw [← overlapRH]
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩
  · filter_upwards [e,h] with n a b
    exact (a _).mp b
  · filter_upwards [e,h] with n a b
    exact (a _).mpr b

theorem selection :
    ∃ p : ℕ → Q, ∀ᶠ n in atTop, fits (squareError n) (squareError n)
      |mid (squareError n) (squareError n)| (p n) := by
  have a (n : ℕ) : ∃ q : Q, |squareError n| ≤ 1/4 →
      fits (squareError n) (squareError n) |mid (squareError n) (squareError n)| q := by
    by_cases h : |squareError n| ≤ 1/4
    · obtain ⟨q,b⟩ := attained _ _ h h
      exact ⟨q,fun _ => b⟩
    · exact ⟨1,fun e => (h e).elim⟩
  choose p b using a
  refine ⟨p,?_⟩
  filter_upwards [vanishes.abs.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))] with n h
  exact b n (le_of_lt h)

#print axioms selection
#print axioms stability
#print axioms lock
#print axioms attained
#print axioms invariantRH
end
end NativePrimeInvariant
