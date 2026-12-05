/- GID: D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PellSharpDiagonal
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Pell half-turns attain the inverse-square diagonal reading at unbounded least rational heights. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal
open scoped Quaternion

/-- The signed dot product of the vector (1,1,1) with its quaternion conjugate. -/
def diagonalReading (q : ℍ[ℚ]) : ℚ :=
  let result := q * (⟨0, 1, 1, 1⟩ : ℍ[ℚ]) * star q
  result.imI + result.imJ + result.imK

/-- Rational pure quaternion with an explicitly supplied common denominator. -/
def pureRotor (H x y z : ℤ) : ℍ[ℚ] :=
  ⟨0, (x : ℚ) / H, (y : ℚ) / H, (z : ℚ) / H⟩

/-- Multiplication by the integer k makes all four rational coordinates integral. -/
def Clears (k : ℤ) (q : ℍ[ℚ]) : Prop :=
  ∃ a b c d : ℤ, (k : ℚ)*q.re=a ∧ (k : ℚ)*q.imI=b ∧
    (k : ℚ)*q.imJ=c ∧ (k : ℚ)*q.imK=d

private lemma pellParameters (n : ℕ) :
    ∃ z h : ℤ, 0 ≤ z ∧ (n : ℤ) ≤ h ∧ 2*(3*z+1)^2-3*(2*h+1)^2 = -1 := by
  induction n with
  | zero => exact ⟨0, 0, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨z,h,hz,hn,eqn⟩ := ih
    refine ⟨49*z+40*h+36, 60*z+49*h+44, ?_, ?_, ?_⟩
    · omega
    · omega
    · linear_combination eqn

private lemma pureReading (H x y z : ℤ) (pos : 0 < H)
    (norm : x^2+y^2+z^2=H^2) :
    Quaternion.normSq (pureRotor H x y z) = 1 ∧
      (H : ℚ)^2 * diagonalReading (pureRotor H x y z) =
        2*(x+y+z : ℚ)^2-3*(H : ℚ)^2 := by
  have h : (H:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt pos)
  have hn : (x:ℚ)^2+(y:ℚ)^2+(z:ℚ)^2=(H:ℚ)^2 := by exact_mod_cast norm
  constructor
  · simp [Quaternion.normSq_def',pureRotor]
    field_simp
    linear_combination hn
  · simp [diagonalReading,pureRotor]
    field_simp
    linear_combination -3*hn

private lemma leastHeight (H x y z k : ℤ) (pos : 0 < H)
    (pell : 2*(x+y+z)^2-3*H^2 = -1) (hc : Clears k (pureRotor H x y z)) :
    H ∣ k := by
  obtain ⟨_,b,c,d,_,hb,hc,hd⟩ := hc
  have h : (H:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt pos)
  change (k:ℚ)*((x:ℚ)/H)=b at hb
  change (k:ℚ)*((y:ℚ)/H)=c at hc
  change (k:ℚ)*((z:ℚ)/H)=d at hd
  field_simp at hb hc hd
  have hx : k*x=H*b := by exact_mod_cast hb
  have hy : k*y=H*c := by exact_mod_cast hc
  have hz : k*z=H*d := by exact_mod_cast hd
  refine ⟨3*k*H-2*(x+y+z)*(b+c+d), ?_⟩
  linear_combination k*pell - 2*(x+y+z)*(hx+hy+hz)

/-- Arbitrarily large least denominators attain the exact signed diagonal reading -1/H². -/
theorem unbounded_pell_rotors (bound : ℕ) :
    ∃ H x y z : ℤ, (bound:ℤ) < H ∧
      2*(x+y+z)^2-3*H^2 = -1 ∧
      Quaternion.normSq (pureRotor H x y z) = 1 ∧
      (H:ℚ)^2 * diagonalReading (pureRotor H x y z) = -1 ∧
      Clears H (pureRotor H x y z) ∧
      ∀ k : ℤ, Clears k (pureRotor H x y z) → H ∣ k := by
  obtain ⟨z,h,hz,hb,he⟩ := pellParameters bound
  let H := 2*h+1
  let x := z+h+1
  let y := z-h
  have pos : 0<H := by dsimp [H]; omega
  have sum : x+y+z = 3*z+1 := by dsimp [x,y]; ring
  have pell : 2*(x+y+z)^2-3*H^2 = -1 := by simpa only [sum,H] using he
  have norm : x^2+y^2+z^2=H^2 := by
    dsimp [x,y,H]
    nlinarith [he]
  obtain ⟨unit,read⟩ := pureReading H x y z pos norm
  refine ⟨H,x,y,z,by dsimp [H]; omega,pell,unit,?_,?_,fun k => leastHeight H x y z k pos pell⟩
  · rw [read]; exact_mod_cast pell
  · have hn : (H:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt pos)
    refine ⟨0,x,y,z,by simp [pureRotor],?_,?_,?_⟩ <;> simp [pureRotor] <;> field_simp

end D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal
