/- GID: D5/S3/Arith/CyclotomicFields/RelativeNormResidue
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/RelativeNormResidue
   mirror-E: none(waiver:relative-principal-unit-residue)
   anchors: []
   utility: none
   digest: First-order unit and cube residues in a prescribed ideal layer, with a split/inert field identity. -/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace D5.S3.Arith.CyclotomicFields.RelativeNormResidue

/-- First-order expansion in the square of a prescribed ramification layer. -/
theorem principal_unit_linear {R : Type*} [CommRing R] (P : Ideal R)
    (r : ℕ) (x : R) (hx : x ∈ P^r) (j : ℕ) :
    (1+x)^j-1-(j:R)*x ∈ P^(r+r) := by
  have hx2 : x*x ∈ P^(r+r) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hx hx
  induction j with
  | zero => simp
  | succ j ih =>
    have he : (1+x)^(j+1)-1-((j+1:ℕ):R)*x =
        (1+x)*((1+x)^j-1-(j:R)*x)+(j:R)*(x*x) := by
      push_cast
      rw [pow_succ]
      ring
    rw [he]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ hx2)

/-- Cubing adds one full absolute ramification degree to the first correction
when its original depth is more than half that degree. -/
theorem cube_principal_unit_linear {R : Type*} [CommRing R] (P : Ideal R)
    (m r : ℕ) (x : R) (hx : x ∈ P^r) (h3 : (3:R) ∈ P^m)
    (hdeep : m+1 ≤ r+r) :
    (1+x)^3-1-3*x ∈ P^(m+r+1) := by
  have hx2 : x*x ∈ P^(r+r) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hx hx
  have hxx : (3:R)*(x*x) ∈ P^(m+(r+r)) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul h3 hx2
  have hxxx : (x*x)*x ∈ P^(r+r+r) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hx2 hx
  have he : (1+x)^3-1-3*x = 3*(x*x)+(x*x)*x := by ring
  rw [he]
  exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) hxx)
    (Ideal.pow_le_pow_right (by omega) hxxx)

/-- All iterated 3-power corrections in the graded quotient. An actual
uniformizer and nonzero leading residue turn the congruence into exact valuation. -/
theorem iterated_cube_residue {R : Type*} [CommRing R] (P : Ideal R)
    (m r : ℕ) (x : R) (hx : x ∈ P^r) (h3 : (3:R) ∈ P^m)
    (hdeep : m+1 ≤ r+r) (k : ℕ) :
    (1+x)^(3^k)-1-(3:R)^k*x ∈ P^(r+m*k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := (1+x)^(3^k)-1
    have hlead : (3:R)^k*x ∈ P^(r+m*k) := by
      rw [add_comm, pow_add]
      exact Ideal.mul_mem_mul (by rw [pow_mul]; exact Ideal.pow_mem_pow h3 _) hx
    have hz : z ∈ P^(r+m*k) := by
      have hi := Ideal.pow_le_pow_right (show r+m*k ≤ r+m*k+1 by omega) ih
      have hh := Ideal.add_mem _ hi hlead
      convert hh using 1; dsimp [z]; ring
    have hfirst := cube_principal_unit_linear P m (r+m*k) z hz h3 (by omega)
    have hrest : (3:R)*(z-(3:R)^k*x) ∈ P^(m+(r+m*k+1)) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul h3 ih
    rw [Nat.mul_succ]
    have ha : r + (m*k+m)+1 = m+(r+m*k)+1 := by omega
    rw [ha]
    have hb : m+(r+m*k+1) = m+(r+m*k)+1 := by omega
    rw [hb] at hrest
    have hsum := Ideal.add_mem _ hfirst hrest
    rw [pow_succ (3:ℕ), pow_mul]
    convert hsum using 1; dsimp [z]; rw [pow_succ (3:R)]; ring
     
/-- Away from residue characteristic two the two normalized Frobenius signs
cannot both describe a unit residue. -/
theorem split_inert_distinguished {F : Type*} [Field F] (a : F)
    (ha : a ≠ 0) (h2 : (2:F) ≠ 0) : a ≠ -a := by
  intro he
  apply (mul_ne_zero h2 ha)
  calc
    2*a = a+a := by ring
    _ = -a+a := congrArg (fun z => z+a) he
    _ = 0 := neg_add_cancel a

#print axioms iterated_cube_residue
#print axioms principal_unit_linear
#print axioms cube_principal_unit_linear
#print axioms split_inert_distinguished
end D5.S3.Arith.CyclotomicFields.RelativeNormResidue
