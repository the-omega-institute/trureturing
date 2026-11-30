/- GID: D5/S3/Geometry/Distances/PellRotationSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/PellRotationSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd denominator products force a rotation gap, attained by an unbounded family of Gaussian pairs. -/

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

namespace D5.S3.Geometry.Distances.PellRotationSeparation

/-- Scaled squared distance determined by the scalar part and the two denominator factors. -/
def gap (m n c : ℕ) : ℚ := 4*(2*((m*n:ℕ):ℚ)-(c:ℚ)^2)/((m*n:ℕ):ℚ)

/-- Cosine and sine of the planar adjoint rotation of the Gaussian spinor a+bi. -/
def turn (a b : ℚ) : ℚ × ℚ :=
  ((a^2-b^2)/(a^2+b^2), 2*a*b/(a^2+b^2))

/-- Squared Frobenius distance of the rotations represented by two cosine-sine pairs. -/
def frobeniusSq (x y : ℚ × ℚ) : ℚ := 2*((x.1-y.1)^2+(x.2-y.2)^2)

/-- Consecutive coordinates of the silver-ratio recurrence. -/
def pair : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | j+1 => let (a,b) := pair j; (2*a+b,a)

private theorem control (j : ℕ) :
    let (a,b) := pair j
    (j:ℤ)+1 ≤ a ∧ 0 ≤ b ∧ Odd (a^2+b^2) ∧ (a^2-2*a*b-b^2)^2=1 := by
  induction j with
  | zero => norm_num [pair]
  | succ j ih =>
    rcases hpair : pair j with ⟨a,b⟩
    simp [pair, hpair] at ih ⊢
    rcases ih with ⟨ha,hb,⟨u,hu⟩,hi⟩
    refine ⟨by omega,by omega,⟨u+2*a*(a+b), by nlinarith⟩,?_⟩
    have eq : (2*a+b)^2-2*(2*a+b)*a-a^2 = -(a^2-2*a*b-b^2) := by ring
    rw [eq]
    rcases hi with h|h
    · right; linarith
    · left; linarith

/-- The arithmetic lower bound is sharp exactly at saturated denominator factors and
a negative Pell solution. An unbounded sequence of explicit planar rotations attains it. -/
theorem sharp_odd_cap :
    (∀ D m n c : ℕ, m ≤ D → n ≤ D → Odd (m*n) → c^2 ≤ 2*(m*n) →
      4/(D:ℚ)^2 ≤ 4/((m*n:ℕ):ℚ) ∧ 4/((m*n:ℕ):ℚ) ≤ gap m n c ∧
        (gap m n c = 4/(D:ℚ)^2 ↔ m=D ∧ n=D ∧ c^2+1=2*D^2)) ∧
    (∀ j : ℕ, let (a,b) := pair j
     let d := a^2+b^2
     let c := a^2+2*a*b-b^2
     (j:ℤ)+1 ≤ d ∧ Odd d ∧ (a^2-2*a*b-b^2)^2=1 ∧ c^2+1=2*d^2 ∧
       frobeniusSq (turn a b) (turn (a+b) (a-b)) = 4/(d:ℚ)^2) := by
  constructor
  · intro D m n c hm hn hodd hc
    have mnpos : 0 < m*n := by rcases hodd with ⟨k,hk⟩; omega
    have hprod : m*n ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul hm hn
    have dpos : 0 < D := by by_contra! hz; simp_all
    have neq : c^2 ≠ 2*(m*n) := by
      intro he
      rcases hodd with ⟨k,hk⟩
      have z : (c:ℤ)^2=2*(2*(k:ℤ)+1) := by exact_mod_cast he.trans (by rw [hk])
      have e := Int.sq_emod_four (c:ℤ)
      rw [z] at e
      omega
    have strict := lt_of_le_of_ne hc neq
    have mc : (0:ℚ) < (m*n:ℕ) := by exact_mod_cast mnpos
    have dc : (0:ℚ) < (D:ℚ)^2 := by positivity
    have prodQ : ((m*n:ℕ):ℚ) ≤ (D:ℚ)^2 := by exact_mod_cast hprod
    have defect : 1 ≤ 2*((m*n:ℕ):ℚ)-(c:ℚ)^2 := by
      have : c^2+1 ≤ 2*(m*n) := strict
      have q : (c:ℚ)^2+1 ≤ 2*((m*n:ℕ):ℚ) := by exact_mod_cast this
      linarith
    have raw : 4/((m*n:ℕ):ℚ) ≤ gap m n c := by
      unfold gap
      exact div_le_div_of_nonneg_right (by linarith) mc.le
    have cap : 4/(D:ℚ)^2 ≤ 4/((m*n:ℕ):ℚ) := by gcongr
    refine ⟨cap, raw, ?_⟩
    constructor
    · intro eq
      have denEq := le_antisymm cap (eq ▸ raw)
      have den : m*n=D^2 := by
        have : ((m*n:ℕ):ℚ)=(D:ℚ)^2 := by field_simp at denEq; linarith
        exact_mod_cast this
      have mm : m=D := by
        by_contra! h
        have := Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne hm h) hn dpos
        nlinarith
      have nn : n=D := by
        by_contra! h
        have := Nat.mul_lt_mul_of_le_of_lt hm (lt_of_le_of_ne hn h) dpos
        nlinarith
      refine ⟨mm,nn,?_⟩
      subst m; subst n; unfold gap at eq; push_cast at eq; field_simp at eq
      exact_mod_cast (show (c:ℚ)^2+1=2*(D:ℚ)^2 by nlinarith [eq])
    · rintro ⟨hm',hn',h⟩
      subst m; subst n
      have hc' : (c:ℚ)^2+1=2*(D:ℚ)^2 := by exact_mod_cast h
      unfold gap; push_cast; rw [← pow_two]; rw [show 2*(D:ℚ)^2-(c:ℚ)^2=1 by linarith]; ring
  · intro D
    have h := control D
    rcases hpair : pair D with ⟨a,b⟩
    simp only [hpair] at h
    rcases h with ⟨ha,hb,odd,unit⟩
    have apos : 0<a := by omega
    have den : 0 < (a:ℚ)^2+(b:ℚ)^2 := by positivity
    have pell : (a^2+2*a*b-b^2)^2+1=2*(a^2+b^2)^2 := by nlinarith [unit]
    refine ⟨?_,odd,unit,pell,?_⟩
    · nlinarith [mul_nonneg (show 0≤a by omega) (show 0≤a-1 by omega),sq_nonneg b]
    · have u : ((a:ℚ)^2-2*a*b-(b:ℚ)^2)^2=1 := by exact_mod_cast unit
      have formula (x y : ℚ) (hxy : 0<x^2+y^2) :
          frobeniusSq (turn x y) (turn (x+y) (x-y)) =
          4*(x^2-2*x*y-y^2)^2/(x^2+y^2)^2 := by
        unfold frobeniusSq turn
        rw [show (x+y)^2+(x-y)^2=2*(x^2+y^2) by ring]
        field_simp
        ring
      push_cast
      rw [formula _ _ den, u]; ring
end D5.S3.Geometry.Distances.PellRotationSeparation
