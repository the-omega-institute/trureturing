/- GID: D5/S3/Arith/Lattices/Golay/TwoAnchorInverse
   generality: I
   mirror-B: D5/B/S3/Arith/Lattices/Golay/TwoAnchorInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform sparse two-sided reconstruction for the two-anchor exterior probes. -/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The row types retain the anchors, optional even singleton, later frame pairs,
and the single final cross-group coupling. No finite inverse certificates occur. -/

namespace D5.S3.Arith.Lattices.Golay.TwoAnchorInverse

abbrev Group (m : ℕ) := Fin (2*m-2)
abbrev Singleton (m : ℕ) := {t : Group m // t.val % 2 = 0}
abbrev Pair (m : ℕ) := {p : Group m × Fin (m-1) // p.1.val/2 < p.2.val}

/-- The same typed carrier labels the unknown exterior coefficients and measurements. -/
inductive Index (m : ℕ)
  | anchor (t : Group m) (k : Fin 2)
  | singleton (t : Singleton m)
  | pair (p : Pair m) (k : Fin 2)
  | final
  deriving DecidableEq, Fintype

variable {F : Type*} [Field F]

/-- The determinant of the two terminal anchor rows. -/
def delta (a b : F) := (a-b)^2 + 4*b^2

/-- Explicit inverse of F0 = [[a-b,2b],[-2b,a-b]]. -/
def anchorInverse (a b : F) (u v : F) : Fin 2 → F :=
  fun k => if k = 0 then ((a-b)*u-2*b*v)/delta a b
    else (2*b*u+(a-b)*v)/delta a b

private theorem anchor_left (a b : F) (hd : delta a b ≠ 0) (x z : F) :
    anchorInverse a b ((a-b)*x+2*b*z) (-2*b*x+(a-b)*z) 0 = x ∧
    anchorInverse a b ((a-b)*x+2*b*z) (-2*b*x+(a-b)*z) 1 = z := by
  dsimp [anchorInverse]
  constructor <;> apply (div_eq_iff hd).2 <;> dsimp [delta] <;> ring

private theorem anchor_right (a b : F) (hd : delta a b ≠ 0) (u v : F) :
    (a-b)*anchorInverse a b u v 0+2*b*anchorInverse a b u v 1 = u ∧
    -2*b*anchorInverse a b u v 0+(a-b)*anchorInverse a b u v 1 = v := by
  dsimp [anchorInverse]
  constructor <;> field_simp <;> dsimp [delta] at * <;> ring

private def first (m : ℕ) (hm : 2 ≤ m) : Group m := ⟨0, by omega⟩
private def second (m : ℕ) (hm : 2 ≤ m) : Group m := ⟨1, by omega⟩

/-- The common last-frame contribution to the ordinary rows of group t. -/
def tail {R : Type*} [CommRing R] (a b : R) {m : ℕ} (x : Index m → R) (t : Group m) : R :=
  a*x (.anchor t 0)+b*x (.anchor t 1)

/-- The actual sparse measurements, including the two off-diagonal final entries. -/
def forward {R : Type*} [CommRing R] (a b : R) {m : ℕ} (hm : 2 ≤ m)
    (x : Index m → R) : Index m → R
  | .anchor t k => if k = 0 then (a-b)*x (.anchor t 0)+2*b*x (.anchor t 1)
      else -2*b*x (.anchor t 0)+(a-b)*x (.anchor t 1)
  | .singleton t => a*x (.singleton t)+tail a b x t.val
  | .pair p k => if k = 0 then a*x (.pair p 0)+b*x (.pair p 1)+tail a b x p.val.1
      else -b*x (.pair p 0)+b*x (.pair p 1)+tail a b x p.val.1
  | .final => a*x .final-a*x (.anchor (first m hm) 0)-b*x (.anchor (second m hm) 0)

/-- Recovered anchor coordinates, used before any ordinary row is inverted. -/
def anchors (a b : F) {m : ℕ} (y : Index m → F) (t : Group m) : Fin 2 → F :=
  anchorInverse a b (y (.anchor t 0)) (y (.anchor t 1))

def recoveredTail (a b : F) {m : ℕ} (y : Index m → F) (t : Group m) : F :=
  a*anchors a b y t 0+b*anchors a b y t 1

/-- Anchors first, then singleton and Q pairs, then the final coupling.
The divisions by b occur only in a constructor whose type is empty at m=2. -/
def inverse (a b : F) {m : ℕ} (hm : 2 ≤ m) (y : Index m → F) : Index m → F
  | .anchor t k => anchors a b y t k
  | .singleton t => (y (.singleton t)-recoveredTail a b y t.val)/a
  | .pair p k => if k = 0 then y (.pair p 0)-y (.pair p 1)
      else y (.pair p 0)+(a/b)*y (.pair p 1)-recoveredTail a b y p.val.1/b
  | .final => y .final/a+anchors a b y (first m hm) 0+
      (b/a)*anchors a b y (second m hm) 0

private theorem pair_b_ne_zero {m : ℕ} (b : F) (hb : m = 2 ∨ b ≠ 0) (p : Pair m) :
    b ≠ 0 := by
  rcases hb with rfl | hb
  · have := p.property
    have := p.val.1.isLt
    have := p.val.2.isLt
    omega
  · exact hb

/-- The sparse reconstruction is a left inverse in every dimension, including m=2,b=0. -/
theorem inverse_forward (a b : F) (hab : a + b = 1) (ha : a ≠ 0)
    (hd : delta a b ≠ 0) {m : ℕ} (hm : 2 ≤ m) (hb : m = 2 ∨ b ≠ 0)
    (x : Index m → F) : inverse a b hm (forward a b hm x) = x := by
  have hz (t : Group m) (k : Fin 2) :
      anchors a b (forward a b hm x) t k = x (.anchor t k) := by
    have h := anchor_left a b hd (x (.anchor t 0)) (x (.anchor t 1))
    fin_cases k
    · exact h.1
    · exact h.2
  have ht (t : Group m) : recoveredTail a b (forward a b hm x) t = tail a b x t := by
    simp only [recoveredTail, hz, tail]
  funext i
  cases i with
  | anchor t k => exact hz t k
  | singleton t =>
    dsimp only [inverse, forward]
    rw [ht]
    field_simp
    ring
  | pair p k =>
    have hb' := pair_b_ne_zero b hb p
    fin_cases k <;> simp [inverse, forward, ht]
    · linear_combination (x (.pair p 0)) * hab
    · field_simp
      linear_combination (b*x (.pair p 1)+tail a b x p.val.1) * hab
  | final =>
    simp only [inverse, forward, hz]
    field_simp
    ring

/-- The same formula is a right inverse on arbitrary measurements. -/
theorem forward_inverse (a b : F) (hab : a + b = 1) (ha : a ≠ 0)
    (hd : delta a b ≠ 0) {m : ℕ} (hm : 2 ≤ m) (hb : m = 2 ∨ b ≠ 0)
    (y : Index m → F) : forward a b hm (inverse a b hm y) = y := by
  have ht (t : Group m) : tail a b (inverse a b hm y) t = recoveredTail a b y t := rfl
  funext i
  cases i with
  | anchor t k =>
    have h := anchor_right a b hd (y (.anchor t 0)) (y (.anchor t 1))
    fin_cases k
    · exact h.1
    · exact h.2
  | singleton t =>
    simp only [forward, inverse, ht]
    field_simp
    ring
  | pair p k =>
    have hb' := pair_b_ne_zero b hb p
    fin_cases k <;> simp [forward, inverse, ht] <;> field_simp
    · linear_combination (y (.pair p 0)) * hab
    · linear_combination (y (.pair p 1)) * hab
  | final =>
    simp only [forward, inverse]
    field_simp
    ring

/-- The sparse forward map as a linear map, with its coefficients unchanged. -/
def forwardMap {R : Type*} [CommRing R] (a b : R) {m : ℕ} (hm : 2 ≤ m) :
    (Index m → R) →ₗ[R] (Index m → R) where
  toFun := forward a b hm
  map_add' x y := by
    funext i
    cases i <;> simp only [forward, tail, Pi.add_apply, mul_add] <;> (try split_ifs) <;> ring
  map_smul' c x := by
    funext i
    cases i <;> simp only [forward, tail, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      <;> (try split_ifs) <;> ring

/-- A uniform linear equivalence with the displayed sparse inverse as its actual inverse. -/
def equiv (a b : F) (hab : a + b = 1) (ha : a ≠ 0) (hd : delta a b ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) (hb : m = 2 ∨ b ≠ 0) : (Index m → F) ≃ₗ[F] (Index m → F) :=
  { forwardMap a b hm with
    invFun := inverse a b hm
    left_inv x := inverse_forward a b hab ha hd hm hb x
    right_inv y := forward_inverse a b hab ha hd hm hb y }

#print axioms inverse_forward
#print axioms forward_inverse

end D5.S3.Arith.Lattices.Golay.TwoAnchorInverse
