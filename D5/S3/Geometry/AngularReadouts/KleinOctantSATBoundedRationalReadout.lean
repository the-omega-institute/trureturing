/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBoundedRationalReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBoundedRationalReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover a small rational remainder from a scaled exact sample. Bound the denominator search and show that nearest rational approximation with the same denominator cap gives the same result. -/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedRationalReadout
set_option autoImplicit false

def scale (D R : ℕ) : ℕ := 2*D*R+1

private def numerator (M q : ℕ) (y : ℚ) : ℤ := round ((q : ℚ)*y/M)

private def accepts (D R : ℕ) (y : ℚ) (q : ℕ) : Bool :=
  decide (0<q ∧ |(q : ℚ)*y-(scale D R : ℚ)*(numerator (scale D R) q y : ℚ)|≤(R : ℚ))

/-- A finite reference implementation. The denominator of the input matrix is not an argument. -/
def decode (D R : ℕ) (y : ℚ) : ℚ :=
  match (List.range (D+1)).find? (accepts D R y) with
  | none => 0
  | some q => y-(scale D R : ℚ)*(numerator (scale D R) q y : ℚ)/q

private theorem margin {d D R : ℕ} (hd : 0<d) (hdD : d≤D) :
    2*(R : ℚ)<(scale D R : ℚ) := by
  have hD : 1≤(D : ℚ) := by exact_mod_cast (show 1≤D by omega)
  have hR : 0≤(R : ℚ) := Nat.cast_nonneg _
  simp only [scale,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hD) hR]

/-- Integer numerators with bounded denominators are separated by a nonzero integer determinant. -/
theorem unique_fraction {D R d q : ℕ} {u p : ℤ} {y : ℚ} (hd : d≤D) (hq : q≤D)
    (hu : |(d : ℚ)*y-(scale D R : ℚ)*u|≤R)
    (hp : |(q : ℚ)*y-(scale D R : ℚ)*p|≤R) : (d : ℤ)*p=(q : ℤ)*u := by
  let M : ℚ := scale D R
  have hM : 0<M := by dsimp [M,scale]; positivity
  have h₁ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℚ) d)
  have h₂ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℚ) q)
  have hsum : M*|(d : ℚ)*p-(q : ℚ)*u| ≤ (d : ℚ)*R+(q : ℚ)*R := by
    rw [←abs_of_pos hM,←abs_mul]
    rw [show M*((d : ℚ)*p-(q : ℚ)*u)=
      (q : ℚ)*((d : ℚ)*y-M*u)-(d : ℚ)*((q : ℚ)*y-M*p) by ring]
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q),abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) d)]
    dsimp only [M] at *
    linarith
  have hR : 0≤(R : ℚ) := Nat.cast_nonneg _
  have hsmall : (d : ℚ)*R+(q : ℚ)*R<M := by
    have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ).mpr hd) hR
    have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ).mpr hq) hR
    dsimp [M,scale]; push_cast; linarith
  have hdet : |(d : ℚ)*p-(q : ℚ)*u|<1 := by
    exact (mul_lt_mul_iff_right₀ hM).mp ((hsum.trans_lt hsmall).trans_eq (mul_one M).symm)
  have hz : |(d : ℤ)*p-(q : ℤ)*u|<1 := by exact_mod_cast hdet
  obtain ⟨hl,hr⟩ := abs_lt.mp hz
  omega

/-- The nearest fraction to y/M with denominator at most D is unique, even in a tie-breaking implementation. -/
theorem nearest {D R d q : ℕ} {u p : ℤ} {y : ℚ} (hd : 0<d) (hq : 0<q) (hqD : q≤D)
    (hu : |(d : ℚ)*y-(scale D R : ℚ)*u|≤R)
    (hp : |y/scale D R-(p : ℚ)/q|≤|y/scale D R-(u : ℚ)/d|) :
    (p : ℚ)/q=(u : ℚ)/d := by
  let M : ℚ := scale D R
  have hM : 0<M := by dsimp [M,scale]; positivity
  have hd' : 0<(d : ℚ) := by exact_mod_cast hd
  have hq' : 0<(q : ℚ) := by exact_mod_cast hq
  have error : |y/M-(u : ℚ)/d| *(M*d)≤R := by
    rw [←abs_of_pos (mul_pos hM hd'),←abs_mul]
    convert hu using 2
    field_simp
    dsimp [M]; ring
  have both := (abs_sub_le ((p : ℚ)/q) (y/M) ((u : ℚ)/d))
  rw [abs_sub_comm ((p : ℚ)/q) (y/M)] at both
  change |y/M-(p : ℚ)/q|≤|y/M-(u : ℚ)/d| at hp
  have twice : |(p : ℚ)/q-(u : ℚ)/d|≤2*|y/M-(u : ℚ)/d| := by linarith
  have scaled := mul_le_mul_of_nonneg_right twice (mul_pos hM hd').le
  have small : M*|(d : ℚ)*p-(q : ℚ)*u|≤2*(q : ℚ)*R := by
    calc
      _ = (q : ℚ)*(|(p : ℚ)/q-(u : ℚ)/d| *(M*d)) := by
        rw [show (d : ℚ)*p-(q : ℚ)*u=((p : ℚ)/q-(u : ℚ)/d)*(q*d) by field_simp]
        rw [abs_mul,abs_of_pos (mul_pos hq' hd')]
        ring
      _ ≤ (q : ℚ)*(2*R) := by apply mul_le_mul_of_nonneg_left _ hq'.le; linarith
      _ = _ := by ring
  have gap : 2*(q : ℚ)*R<M := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ).mpr hqD) (Nat.cast_nonneg (α:=ℚ) R)
    dsimp [M,scale]; push_cast; linarith
  have h := (mul_lt_mul_iff_right₀ hM).mp ((small.trans_lt gap).trans_eq (mul_one M).symm)
  have hz : |(d : ℤ)*p-(q : ℤ)*u|<1 := by exact_mod_cast h
  obtain ⟨lo,hi⟩ := abs_lt.mp hz
  have det : (d : ℤ)*p=(q : ℤ)*u := by omega
  apply (div_eq_div_iff hq'.ne' hd'.ne').mpr
  simpa [mul_comm] using (show (d : ℚ)*p=(q : ℚ)*u by exact_mod_cast det)

theorem recover {D R d : ℕ} {u z : ℤ} {y : ℚ} (hd : 0<d) (hdD : d≤D)
    (hz : z.natAbs≤R) (hy : (d : ℚ)*y=(scale D R : ℚ)*u+z) :
    decode D R y=(z : ℚ)/d := by
  let M := scale D R
  have hM : 0<(M : ℚ) := by dsimp [M,scale]; positivity
  have hz' : |(z : ℚ)|≤(R : ℚ) := by exact_mod_cast (Int.natCast_natAbs z ▸ Nat.cast_le (α:=ℤ).mpr hz)
  have close : |(d : ℚ)*y-(M : ℚ)*u|≤R := by rw [hy]; simpa [M] using hz'
  have ptrue : numerator M d y=u := by
    apply round_eq_iff.mpr
    obtain ⟨lo,hi⟩ := abs_le.mp hz'
    have h := margin (R:=R) hd hdD
    change 2*(R : ℚ)<(M : ℚ) at h
    constructor
    · apply (le_div_iff₀ hM).mpr
      change (d : ℚ)*y=(M : ℚ)*u+z at hy
      linarith
    · apply (div_lt_iff₀ hM).mpr
      change (d : ℚ)*y=(M : ℚ)*u+z at hy
      linarith
  have yes : accepts D R y d=true := by
    apply decide_eq_true
    exact ⟨hd,ptrue ▸ close⟩
  unfold decode
  cases h : (List.range (D+1)).find? (accepts D R y) with
  | none => exact (List.find?_eq_none.mp h d (List.mem_range.mpr (by omega)) yes).elim
  | some q =>
    have hqD : q≤D := by have := List.mem_range.mp (List.mem_of_find?_eq_some h); omega
    have acc := List.find?_some h
    unfold accepts at acc
    obtain ⟨hq,hp⟩ := of_decide_eq_true acc
    have det := unique_fraction hdD hqD close hp
    have det' : (d : ℚ)*(numerator M q y : ℚ)=(q : ℚ)*u := by exact_mod_cast det
    have hd' : (d : ℚ)≠0 := by exact_mod_cast hd.ne'
    have hq' : (q : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hq)
    change y-(M : ℚ)*(numerator M q y : ℚ)/q=(z : ℚ)/d
    field_simp
    change (d : ℚ)*y=(M : ℚ)*u+z at hy
    linear_combination (q : ℚ)*hy-(M : ℚ)*det'

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedRationalReadout
